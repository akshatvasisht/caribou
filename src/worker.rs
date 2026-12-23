use crate::wire::{self, Res, Settings, Stamp};
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::unix::net::UnixDatagram;
use std::os::unix::process::CommandExt;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::thread::sleep;
use std::time::{Duration, Instant};

type Attempt = (u64, u64);

const POLL: Duration = Duration::from_millis(100);
const OUTPUT_BYTES: u64 = 128 * 1024;

struct Worker {
    name: String,
    settings: Settings,
    dir: PathBuf,
    scale: u64,
    config: Value,
    lease: Stamp,
    last_beat: Option<Stamp>,
    ready: HashMap<Attempt, Value>,
    running: HashMap<Attempt, Child>,
    ended: HashSet<Attempt>,
    sent: HashMap<Attempt, u64>,
    reports: VecDeque<(Attempt, Value)>,
}

enum Contact {
    Fine,
    Lost,
    Rejoin,
}

fn systemctl(args: &[&str]) -> Res<String> {
    let out = Command::new("systemctl")
        .arg("--user")
        .args(args)
        .output()?;
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn largest_gpu_mb() -> Res<u64> {
    let mut sizes = Vec::new();
    match Command::new("nvidia-smi")
        .args(["--query-gpu=memory.total", "--format=csv,noheader,nounits"])
        .output()
    {
        Ok(out) if out.status.success() => {
            let text = String::from_utf8(out.stdout)?;
            sizes.extend(text.lines().filter_map(|l| l.trim().parse::<u64>().ok()));
        }
        Ok(_) => println!("nvidia-smi failed, so NVIDIA cards are not used"),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(e.into()),
    }
    if let Ok(cards) = std::fs::read_dir("/sys/class/drm") {
        for card in cards.flatten() {
            if let Ok(bytes) =
                std::fs::read_to_string(card.path().join("device/mem_info_vram_total"))
            {
                sizes.push(bytes.trim().parse::<u64>()? >> 20);
            }
        }
    }
    Ok(sizes.into_iter().max().unwrap_or(0))
}

/// A size given in the settings is not measured: asking a busy GPU can take seconds.
fn capacity(settings: &Settings, name: &str) -> Res<Value> {
    let cores = std::thread::available_parallelism()?.get();
    let memory = std::fs::read_to_string("/proc/meminfo")?;
    let kb: u64 = memory
        .lines()
        .find_map(|l| l.strip_prefix("MemTotal:"))
        .and_then(|l| l.trim().trim_end_matches(" kB").parse().ok())
        .ok_or("cannot read MemTotal")?;
    let ram = (kb / 1024).saturating_sub(settings.num("ram_reserve_mb")?);
    let mut found = json!({"cores": cores, "ram_mb": ram, "local": cores});
    for (kind, amount) in settings.overrides(name).into_iter().flatten() {
        found[kind] = amount.clone();
    }
    if found["vram_mb"].is_null() {
        found["vram_mb"] = largest_gpu_mb()?.into();
    }
    Ok(found)
}

fn worker_unit(name: &str) -> String {
    format!("poolworker-{name}.service")
}

/// systemd kills and restarts a worker that stops sending these, and its jobs stop with it.
fn tell_systemd(message: &str) -> Res<()> {
    let socket = std::env::var("NOTIFY_SOCKET")?;
    UnixDatagram::unbound()?.send_to(message.as_bytes(), socket)?;
    Ok(())
}

fn start_service(settings: &Settings, name: &str, unit: &str) -> Res<()> {
    let hang = settings.num("worker_hang_seconds")? * 1000 / settings.num("time_scale")?.max(1);
    systemctl(&["reset-failed", &format!("pool-{name}-*.scope")])?;
    let started = Command::new("systemd-run")
        .args([
            "--user",
            "--quiet",
            "--collect",
            "--same-dir",
            "--service-type=notify",
        ])
        .args(["--property=Restart=always", "--property=RestartSec=1"])
        .args([
            "--property=StartLimitIntervalSec=0",
            "--property=WatchdogSignal=SIGKILL",
        ])
        .arg(format!("--property=WatchdogSec={hang}ms"))
        .arg(format!("--unit={unit}"))
        .arg(format!("--setenv=PATH={}", std::env::var("PATH")?))
        .arg(format!(
            "--setenv=POOL_SETTINGS={}",
            settings.file().display()
        ))
        .arg(std::env::current_exe()?)
        .args(["worker", name])
        .status()?;
    if !started.success() {
        return Err(format!("could not start {unit}; it may already be running").into());
    }
    println!("started. log: journalctl --user -u {unit}\nstop: systemctl --user stop {unit}");
    Ok(())
}

impl Worker {
    fn unit(&self, (job, attempt): Attempt) -> String {
        format!("pool-{}-{job}-{attempt}.scope", self.name)
    }
    fn log(&self, (job, attempt): Attempt) -> PathBuf {
        self.dir.join(format!("{job}-{attempt}.log"))
    }
    fn units(&self) -> Res<Vec<String>> {
        let pattern = format!("pool-{}-*.scope", self.name);
        let list = systemctl(&[
            "list-units",
            "--state=active,activating,deactivating",
            "--plain",
            "--no-legend",
            &pattern,
        ])?;
        Ok(list
            .lines()
            .filter_map(|l| l.split_whitespace().next())
            .map(String::from)
            .collect())
    }
    fn setting(&self, key: &str) -> Res<u64> {
        self.config[key]
            .as_u64()
            .ok_or(format!("coordinator sent no {key}").into())
    }

    fn wait_to_retry(&self) {
        sleep(Duration::from_millis(1000 / self.scale));
    }

    fn grace(&self) -> Duration {
        Duration::from_millis(self.config["stopTime"].as_u64().unwrap_or(0) / self.scale / 2)
    }

    fn stop_units(
        &mut self,
        stopping: &mut HashMap<Attempt, Child>,
        only: Option<&[String]>,
    ) -> Res<()> {
        let grace = self.grace();
        let begun = Instant::now();
        loop {
            let mut left = self.units()?;
            if let Some(names) = only {
                left.retain(|u| names.contains(u));
            }
            stopping.retain(|_, child| !matches!(child.try_wait(), Ok(Some(_))));
            if left.is_empty() && stopping.is_empty() {
                return Ok(());
            }
            let force = begun.elapsed() >= grace;
            for unit in &left {
                systemctl(&[
                    "kill",
                    if force {
                        "--signal=KILL"
                    } else {
                        "--signal=TERM"
                    },
                    unit,
                ])?;
            }
            if force {
                stopping.values_mut().for_each(|child| drop(child.kill()));
            }
            sleep(POLL);
        }
    }

    fn stop(&mut self, attempts: Vec<Attempt>) -> Res<()> {
        if attempts.is_empty() {
            return Ok(());
        }
        let names: Vec<String> = attempts.iter().map(|a| self.unit(*a)).collect();
        let mut stopping = HashMap::new();
        for attempt in attempts {
            self.ended.insert(attempt);
            if let Some(mut child) = self.running.remove(&attempt) {
                let how = if matches!(child.try_wait(), Ok(Some(_))) {
                    "ended"
                } else {
                    "stopping"
                };
                println!("job {} attempt {}: {how}", attempt.0, attempt.1);
                stopping.insert(attempt, child);
            }
        }
        self.stop_units(&mut stopping, Some(&names))
    }

    fn start(&mut self, attempt: Attempt, job: &Value) -> Res<()> {
        let log = File::options()
            .create(true)
            .append(true)
            .open(self.log(attempt))?;
        let words = job["command"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str);
        let booked = |kind: &str| {
            job["booked"][kind]
                .as_u64()
                .ok_or(format!("coordinator sent no {kind}"))
        };
        let owner = worker_unit(&self.name);
        let child = Command::new("systemd-run")
            .args(["--user", "--scope", "--quiet", "--property=MemorySwapMax=0"])
            .arg(format!("--unit={}", self.unit(attempt)))
            .arg(format!("--property=MemoryMax={}M", booked("ram_mb")?))
            .arg(format!(
                "--property=CPUWeight={}",
                (booked("cores")? * 100).min(10000)
            ))
            .arg(format!("--property=BindsTo={owner}"))
            .arg(format!("--property=After={owner}"))
            .arg(format!(
                "--property=TimeoutStopSec={}ms",
                self.grace().as_millis()
            ))
            .arg("--")
            .args(words)
            .env("POOL_JOB", attempt.0.to_string())
            .env("POOL_ATTEMPT", attempt.1.to_string())
            .stdin(Stdio::null())
            .stdout(log.try_clone()?)
            .stderr(log)
            .process_group(0)
            .spawn()?;
        println!("job {} attempt {}: started", attempt.0, attempt.1);
        self.running.insert(attempt, child);
        Ok(())
    }

    /// Sends the next piece of an attempt's output. False when there is no more for now.
    fn send_output(&mut self, attempt: Attempt) -> Res<bool> {
        let at = self.sent.get(&attempt).copied().unwrap_or(0);
        let mut bytes = Vec::new();
        if let Ok(mut file) = File::open(self.log(attempt)) {
            file.seek(SeekFrom::Start(at))?;
            file.take(OUTPUT_BYTES).read_to_end(&mut bytes)?;
        }
        if bytes.is_empty() {
            return Ok(false);
        }
        let text = wire::bytes_to_text(&bytes);
        let request = json!({"do": "output", "worker": self.name, "job": attempt.0,
            "attempt": attempt.1, "at": at, "text": text});
        if wire::call(&self.settings, &request)?["join"] == true {
            return Ok(false);
        }
        self.sent.insert(attempt, at + bytes.len() as u64);
        Ok(true)
    }

    /// False when it stopped early because a heartbeat is due.
    fn send_rest_of_output(&mut self, attempt: Attempt) -> Res<bool> {
        while self.send_output(attempt)? {
            tell_systemd("WATCHDOG=1")?;
            if self.heartbeat_due()? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn heartbeat_due(&self) -> Res<bool> {
        Ok(match self.last_beat {
            Some(t) => {
                !self.ready.is_empty() || t.elapsed(self.scale)? >= self.setting("heartbeat")?
            }
            None => true,
        })
    }

    fn forget_output(&mut self, attempt: Attempt) {
        self.sent.remove(&attempt);
        let _ = std::fs::remove_file(self.log(attempt));
    }

    fn report(&mut self, kind: &str, attempt: Attempt, exit: Option<i32>, out_of_memory: bool) {
        let report = json!({"do": kind, "worker": self.name, "job": attempt.0,
            "attempt": attempt.1, "exit": exit, "out_of_memory": out_of_memory});
        self.reports.push_back((attempt, report));
    }

    fn ran_out_of_memory(&self, attempt: Attempt) -> Res<bool> {
        let unit = self.unit(attempt);
        let show = |what: &str| systemctl(&["show", what, "--value", &unit]);
        if show("--property=Result")?.trim() != "oom-kill" {
            return Ok(false);
        }
        let booked = show("--property=MemoryMax")?.trim().parse::<u64>()? >> 20;
        let mut log = File::options().append(true).open(self.log(attempt))?;
        writeln!(
            log,
            "pool: stopped for using more memory than it booked ({booked} MB)"
        )?;
        systemctl(&["reset-failed", &unit])?;
        Ok(true)
    }

    fn collect_finished(&mut self) -> Res<()> {
        let mut finished = Vec::new();
        for (attempt, child) in &mut self.running {
            if let Some(status) = child.try_wait()? {
                finished.push((*attempt, status));
            }
        }
        for (attempt, status) in finished {
            self.stop(vec![attempt])?;
            let out_of_memory = self.ran_out_of_memory(attempt)?;
            let ended_by_itself = out_of_memory || status.code().is_some();
            let kind = if ended_by_itself { "complete" } else { "fail" };
            let exit = status.code().unwrap_or(-1);
            self.report(kind, attempt, Some(exit), out_of_memory);
        }
        Ok(())
    }

    /// A hung worker's jobs must be gone before the coordinator hands them on.
    fn check_hang_limit(&self) -> Res<()> {
        let spare = self.setting("coordinatorLease")? - self.setting("workerLease")?;
        let needed = self.settings.num("worker_hang_seconds")? * 1000 + self.setting("stopTime")?;
        if needed > spare {
            return Err("worker_hang_seconds is too long to be safe".into());
        }
        Ok(())
    }

    /// Forgets every earlier attempt: they are taken back, and a new database reuses their numbers.
    fn join(&mut self) -> Res<()> {
        self.stop(self.running.keys().copied().collect())?;
        self.stop_units(&mut HashMap::new(), None)?;
        systemctl(&["reset-failed", &format!("pool-{}-*.scope", self.name)])?;
        self.reports.clear();
        self.ready.clear();
        self.ended.clear();
        self.sent.clear();
        std::fs::remove_dir_all(&self.dir)?;
        std::fs::create_dir(&self.dir)?;
        let mut request = json!({"do": "join", "joins": 0, "worker": self.name,
            "capacity": capacity(&self.settings, &self.name)?});
        let mut told = false;
        loop {
            tell_systemd("WATCHDOG=1")?;
            match wire::call(&self.settings, &request) {
                Ok(reply) if reply["joins"].is_u64() => {
                    request["joins"] = reply["joins"].clone();
                    continue;
                }
                Ok(reply) => {
                    self.config = reply["config"].clone();
                    self.check_hang_limit()?;
                    self.lease = Stamp::now()?;
                    self.last_beat = None;
                    println!("worker {} joined", self.name);
                    return Ok(());
                }
                Err(e) if !told => {
                    println!("waiting to join: {e}");
                    told = true;
                }
                Err(_) => {}
            }
            self.wait_to_retry();
        }
    }

    fn stop_if_lease_ran_out(&mut self) -> Res<()> {
        if self.lease.elapsed(self.scale)? >= self.setting("workerLease")? {
            let lost: Vec<Attempt> = self.running.keys().copied().collect();
            self.stop(lost.clone())?;
            lost.into_iter()
                .for_each(|a| self.report("fail", a, None, false));
            self.ready.clear();
        }
        Ok(())
    }

    fn send_reports(&mut self) -> Contact {
        while let Some((attempt, report)) = self.reports.front().cloned() {
            match self.send_rest_of_output(attempt) {
                Ok(true) => {}
                Ok(false) => {
                    self.reports.rotate_left(1);
                    return Contact::Fine;
                }
                Err(_) => return Contact::Lost,
            }
            match wire::call(&self.settings, &report) {
                Ok(reply) if reply["join"] == true => return Contact::Rejoin,
                Ok(_) => {
                    self.forget_output(attempt);
                    self.reports.pop_front();
                    self.last_beat = None;
                }
                Err(_) => return Contact::Lost,
            }
        }
        Contact::Fine
    }

    fn heartbeat(&mut self) -> Res<Contact> {
        if !self.heartbeat_due()? {
            return Ok(Contact::Fine);
        }
        let sent = Stamp::now()?;
        self.last_beat = Some(sent);
        let running: Vec<&Attempt> = self.running.keys().chain(self.ready.keys()).collect();
        let request = json!({"do": "renew", "worker": self.name, "running": running});
        let Ok(reply) = wire::call(&self.settings, &request) else {
            return Ok(Contact::Lost);
        };
        if reply["join"] == true {
            return Ok(Contact::Rejoin);
        }
        self.lease = sent;
        self.follow(&reply)?;
        Ok(Contact::Fine)
    }

    /// Stops what the reply leaves out, then starts what an answered heartbeat has already listed.
    fn follow(&mut self, reply: &Value) -> Res<()> {
        let wanted: HashMap<Attempt, Value> = reply["jobs"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|j| Some(((j["job"].as_u64()?, j["attempt"].as_u64()?), j.clone())))
            .collect();
        let unwanted: Vec<Attempt> = self
            .running
            .keys()
            .filter(|a| !wanted.contains_key(a))
            .copied()
            .collect();
        self.stop(unwanted.clone())?;
        for attempt in unwanted {
            let _ = self.send_rest_of_output(attempt);
            self.forget_output(attempt);
        }
        let listed = std::mem::take(&mut self.ready);
        for (attempt, job) in wanted {
            if self.running.contains_key(&attempt) || self.ended.contains(&attempt) {
                continue;
            }
            if listed.contains_key(&attempt) {
                self.start(attempt, &job)?;
            } else {
                self.ready.insert(attempt, job);
            }
        }
        Ok(())
    }

    fn work(&mut self) -> Res<()> {
        self.join()?;
        loop {
            sleep(POLL);
            tell_systemd("WATCHDOG=1")?;
            self.stop_if_lease_ran_out()?;
            self.collect_finished()?;
            for attempt in self.running.keys().copied().collect::<Vec<_>>() {
                let _ = self.send_output(attempt);
            }
            let contact = match self.send_reports() {
                Contact::Fine => self.heartbeat()?,
                other => other,
            };
            match contact {
                Contact::Fine => {}
                Contact::Lost => self.wait_to_retry(),
                Contact::Rejoin => self.join()?,
            }
        }
    }
}

pub fn run(settings: &Settings, name: &str) -> Res<()> {
    if name.is_empty()
        || !name
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
    {
        return Err("a worker name may only have lowercase letters and digits".into());
    }
    let unit = worker_unit(name);
    if !std::fs::read_to_string("/proc/self/cgroup")?
        .trim_end()
        .ends_with(&format!("/{unit}"))
    {
        return start_service(settings, name, &unit);
    }
    let dir = settings.path("data")?.join(name);
    std::fs::create_dir_all(&dir)?;
    tell_systemd("READY=1")?;
    Worker {
        name: name.into(),
        settings: settings.clone(),
        dir,
        scale: settings.num("time_scale")?.max(1),
        config: Value::Null,
        lease: Stamp::now()?,
        last_beat: None,
        ready: HashMap::new(),
        running: HashMap::new(),
        ended: HashSet::new(),
        sent: HashMap::new(),
        reports: VecDeque::new(),
    }
    .work()
}
