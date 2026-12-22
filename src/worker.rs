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
const TAIL_BYTES: u64 = 2000;

struct Worker {
    name: String,
    settings: Settings,
    dir: PathBuf,
    scale: u64,
    config: Value,
    running: HashMap<Attempt, Child>,
    ended: HashSet<Attempt>,
    reports: VecDeque<Value>,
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

fn free_disk_mb(dir: &std::path::Path) -> Res<u64> {
    let out = Command::new("df")
        .args(["--output=avail", "-B1M"])
        .arg(dir)
        .output()?;
    let text = String::from_utf8(out.stdout)?;
    Ok(text
        .lines()
        .last()
        .unwrap_or("")
        .trim()
        .parse()
        .map_err(|_| "cannot read free disk space")?)
}

/// A size given in the settings is not measured: asking a busy GPU can take seconds.
fn capacity(settings: &Settings, name: &str, dir: &std::path::Path) -> Res<Value> {
    let cores = std::thread::available_parallelism()?.get();
    let memory = std::fs::read_to_string("/proc/meminfo")?;
    let kb: u64 = memory
        .lines()
        .find_map(|l| l.strip_prefix("MemTotal:"))
        .and_then(|l| l.trim().trim_end_matches(" kB").parse().ok())
        .ok_or("cannot read MemTotal")?;
    let ram = (kb / 1024).saturating_sub(settings.num("ram_reserve_mb")?);
    let disk = free_disk_mb(dir)?.saturating_sub(settings.num("disk_reserve_mb")?);
    let mut found = json!({"cores": cores, "ram_mb": ram,
        "disk_mb": disk, "local": cores});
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

    fn tail(&self, attempt: Attempt) -> Res<String> {
        let mut file = File::open(self.log(attempt))?;
        let size = file.metadata()?.len();
        file.seek(SeekFrom::Start(size.saturating_sub(TAIL_BYTES)))?;
        let mut bytes = Vec::new();
        file.take(TAIL_BYTES).read_to_end(&mut bytes)?;
        Ok(String::from_utf8_lossy(&bytes).into_owned())
    }

    fn report(&mut self, kind: &str, attempt: Attempt, exit: Option<i32>) {
        let output = format!("{}:{}", self.name, self.log(attempt).display());
        let tail = self.tail(attempt).unwrap_or_default();
        self.reports
            .push_back(json!({"do": kind, "worker": self.name, "job": attempt.0,
            "attempt": attempt.1, "output": output, "exit": exit, "tail": tail}));
    }

    fn note_memory_kill(&self, attempt: Attempt) -> Res<()> {
        let unit = self.unit(attempt);
        if systemctl(&["show", "--property=Result", "--value", &unit])?.trim() == "oom-kill" {
            let mut log = File::options().append(true).open(self.log(attempt))?;
            writeln!(log, "pool: stopped for using more memory than it booked")?;
            systemctl(&["reset-failed", &unit])?;
        }
        Ok(())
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
            self.note_memory_kill(attempt)?;
            let kind = if status.success() { "complete" } else { "fail" };
            self.report(kind, attempt, Some(status.code().unwrap_or(-1)));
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
        self.ended.clear();
        std::fs::remove_dir_all(&self.dir)?;
        std::fs::create_dir(&self.dir)?;
        let mut request = json!({"do": "join", "joins": 0, "worker": self.name, "capacity": capacity(&self.settings, &self.name, &self.dir)?,
            "output_dir": self.dir});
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

    fn forget_old_output(&self) -> Res<()> {
        let keep = Duration::from_secs(self.settings.num("keep_days")? * 24 * 60 * 60);
        let busy: Vec<PathBuf> = self.running.keys().map(|a| self.log(*a)).collect();
        for entry in std::fs::read_dir(&self.dir)? {
            let entry = entry?;
            let path = entry.path();
            let old = entry
                .metadata()?
                .modified()?
                .elapsed()
                .is_ok_and(|age| age > keep);
            if old && path.extension().is_some_and(|e| e == "log") && !busy.contains(&path) {
                std::fs::remove_file(path)?;
            }
        }
        Ok(())
    }

    fn work(&mut self) -> Res<()> {
        self.join()?;
        let mut lease = Stamp::now()?;
        let mut last_beat: Option<Stamp> = None;
        let mut ready: HashMap<Attempt, Value> = HashMap::new();
        let mut cleaned: Option<Instant> = None;
        loop {
            sleep(POLL);
            tell_systemd("WATCHDOG=1")?;
            if cleaned.is_none_or(|t| t.elapsed() > Duration::from_secs(24 * 60 * 60)) {
                self.forget_old_output()?;
                cleaned = Some(Instant::now());
            }
            if lease.elapsed(self.scale)? >= self.setting("workerLease")? {
                let lost: Vec<Attempt> = self.running.keys().copied().collect();
                self.stop(lost.clone())?;
                lost.into_iter().for_each(|a| self.report("fail", a, None));
                ready.clear();
            }
            self.collect_finished()?;

            let mut rejoin = false;
            let mut unanswered = false;
            while let Some(report) = self.reports.front() {
                match wire::call(&self.settings, report) {
                    Ok(reply) if reply["join"] == true => rejoin = true,
                    Ok(_) => {
                        self.reports.pop_front();
                        last_beat = None;
                        continue;
                    }
                    Err(_) => unanswered = true,
                }
                break;
            }
            if unanswered {
                self.wait_to_retry();
                continue;
            }
            if !rejoin {
                if let Some(t) = last_beat
                    && ready.is_empty()
                    && t.elapsed(self.scale)? < self.setting("heartbeat")?
                {
                    continue;
                }
                let sent = Stamp::now()?;
                last_beat = Some(sent);
                let running: Vec<Attempt> =
                    self.running.keys().chain(ready.keys()).copied().collect();
                let request = json!({"do": "renew", "worker": self.name, "running": running});
                let reply = match wire::call(&self.settings, &request) {
                    Ok(reply) => reply,
                    Err(_) => {
                        self.wait_to_retry();
                        continue;
                    }
                };
                rejoin = reply["join"] == true;
                if !rejoin {
                    lease = sent;
                    let wanted: HashMap<Attempt, Value> = reply["jobs"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .filter_map(|j| {
                            Some(((j["job"].as_u64()?, j["attempt"].as_u64()?), j.clone()))
                        })
                        .collect();
                    self.stop(
                        self.running
                            .keys()
                            .filter(|a| !wanted.contains_key(a))
                            .copied()
                            .collect(),
                    )?;
                    let listed = std::mem::take(&mut ready);
                    for (attempt, job) in wanted {
                        if self.running.contains_key(&attempt) || self.ended.contains(&attempt) {
                            continue;
                        }
                        if listed.contains_key(&attempt) {
                            self.start(attempt, &job)?;
                        } else {
                            ready.insert(attempt, job);
                        }
                    }
                }
            }
            if rejoin {
                ready.clear();
                self.join()?;
                lease = Stamp::now()?;
                last_beat = None;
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
        running: HashMap::new(),
        ended: HashSet::new(),
        reports: VecDeque::new(),
    }
    .work()
}
