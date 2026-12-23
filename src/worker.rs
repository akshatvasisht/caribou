use crate::wire::{self, Refused, Res, Settings, Stamp};
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs::File;
use std::io::{Read, Seek, SeekFrom};
use std::os::unix::net::UnixDatagram;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::sleep;
use std::time::{Duration, Instant, SystemTime};

type Attempt = (u64, u64);

const POLL: Duration = Duration::from_millis(100);
const OWNER_POLL: Duration = Duration::from_secs(1);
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
    copies: HashMap<Attempt, PathBuf>,
    news: Arc<AtomicBool>,
    load: Value,
    measured: Option<(Stamp, (u64, u64))>,
    owner: Arc<AtomicBool>,
    joined_with_owner: bool,
    ended: HashSet<Attempt>,
    sent: HashMap<Attempt, u64>,
    reports: VecDeque<(Attempt, Value)>,
    /// The coordinator refused a report, so the rest wait for the next heartbeat.
    refused: bool,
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

fn memory_mb(what: &str) -> Res<u64> {
    let memory = std::fs::read_to_string("/proc/meminfo")?;
    let kb: Option<u64> = memory
        .lines()
        .find_map(|l| l.strip_prefix(what))
        .and_then(|l| l.trim().trim_end_matches(" kB").parse().ok());
    Ok(kb.ok_or(format!("cannot read {what}"))? / 1024)
}

fn disk_free_mb(folder: &Path) -> Res<u64> {
    let out = Command::new("df")
        .args(["--output=avail", "--block-size=1M"])
        .arg(folder)
        .output()?;
    let text = String::from_utf8(out.stdout)?;
    Ok(text.lines().last().unwrap_or("").trim().parse()?)
}

/// A size given in the settings is not measured: asking a busy GPU can take seconds.
fn capacity(settings: &Settings, name: &str) -> Res<Value> {
    let cores = std::thread::available_parallelism()?.get();
    let ram = memory_mb("MemTotal:")?.saturating_sub(settings.num("ram_reserve_mb")?);
    let mut found = json!({"cores": cores, "ram_mb": ram, "local": cores});
    for (kind, amount) in settings.overrides(name).into_iter().flatten() {
        found[kind] = amount.clone();
    }
    if found["vram_mb"].is_null() {
        found["vram_mb"] = largest_gpu_mb()?.into();
    }
    Ok(found)
}

fn older_than(path: &Path, days: u64, scale: u64) -> bool {
    let changed = path.metadata().and_then(|m| m.modified());
    let age = changed.map(|t| SystemTime::now().duration_since(t).unwrap_or_default());
    age.is_ok_and(|age| age.as_millis() as u64 * scale >= days * wire::DAY_MS)
}

fn entries(folder: &Path) -> Res<Vec<PathBuf>> {
    let list = std::fs::read_dir(folder)?;
    list.map(|e| Ok(e?.path())).collect()
}

/// Whether someone is at this machine's own keyboard and screen, or left only a short time ago.
/// Remote logins do not count: the coding agents use those.
fn owner_is_here(settings: &Settings) -> Res<bool> {
    let seen = Command::new("loginctl")
        .args(["show-seat", "seat0"])
        .args(["--property=IdleHint", "--property=IdleSinceHint"])
        .output()?;
    let text = String::from_utf8(seen.stdout)?;
    if !seen.status.success() {
        return Ok(false);
    }
    if text.contains("IdleHint=no") {
        return Ok(true);
    }
    let left = text.lines().find_map(|l| l.strip_prefix("IdleSinceHint="));
    let left_ms = left.and_then(|t| t.parse::<u64>().ok()).unwrap_or(0) / 1000;
    let away = wire::now_ms(1).saturating_sub(left_ms) * settings.num("time_scale")?.max(1);
    Ok(away < settings.num("owner_gone_after_minutes")? * 60 * 1000)
}

/// Watches only on machines whose settings say `"yields_to_owner": true`.
fn watch_for_owner(settings: &Settings, name: &str) -> Res<Arc<AtomicBool>> {
    let yields = settings
        .overrides(name)
        .is_some_and(|m| m.get("yields_to_owner") == Some(&true.into()));
    let owner = Arc::new(AtomicBool::new(yields && owner_is_here(settings)?));
    if yields {
        let (settings, owner) = (settings.clone(), owner.clone());
        std::thread::spawn(move || {
            loop {
                sleep(OWNER_POLL);
                if let Ok(here) = owner_is_here(&settings) {
                    owner.store(here, Ordering::Relaxed);
                }
            }
        });
    }
    Ok(owner)
}

/// Tells the main loop to send a heartbeat as soon as the coordinator has something new for it.
fn listen_for_news(settings: Settings, name: String, news: Arc<AtomicBool>) {
    let mut seen = Value::Null;
    loop {
        let request = json!({"do": "news", "worker": name, "seen": seen});
        match wire::call(&settings, &request) {
            Ok(reply) => {
                if reply["seen"] != seen {
                    seen = reply["seen"].clone();
                    news.store(true, Ordering::Relaxed);
                }
            }
            Err(_) => sleep(settings.pause()),
        }
    }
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
    fn file(&self, (job, attempt): Attempt, kind: &str) -> PathBuf {
        self.dir.join(format!("attempts/{job}-{attempt}.{kind}"))
    }
    fn log(&self, attempt: Attempt) -> PathBuf {
        self.file(attempt, "log")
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
        sleep(self.settings.pause());
    }

    /// Leaves most of `stopTime` for the one request that may be timing out when the lease ends.
    fn grace(&self) -> Duration {
        Duration::from_millis(self.config["stopTime"].as_u64().unwrap_or(0) / self.scale / 3)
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
        let stopped: Vec<Attempt> = stopping.keys().copied().collect();
        self.stop_units(&mut stopping, Some(&names))?;
        for attempt in stopped {
            self.copies.remove(&attempt);
        }
        Ok(())
    }

    /// Deleting can take minutes, so the main loop only moves the folder out of the way.
    fn throw_away(&self, path: Option<&Path>) -> Res<()> {
        let trash = self.dir.join("trash");
        std::fs::create_dir_all(&trash)?;
        if let Some(path) = path {
            let age = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH)?;
            std::fs::rename(path, trash.join(age.as_nanos().to_string()))?;
        }
        std::thread::spawn(move || {
            for old in entries(&trash).unwrap_or_default() {
                let _ = std::fs::remove_dir_all(old);
            }
        });
        Ok(())
    }

    /// The project's most recently used copy that no running job has, or a new one.
    fn free_copy(&self, project: &str) -> Res<PathBuf> {
        let root = self.dir.join("copies");
        std::fs::create_dir_all(&root)?;
        let unused_days = self.settings.num("forget_copy_after_days")?;
        let mut best: Option<(SystemTime, PathBuf)> = None;
        for copy in entries(&root)? {
            if self.copies.values().any(|used| *used == copy) {
                continue;
            }
            let label = copy.join("project");
            if older_than(&label, unused_days, self.scale) {
                self.throw_away(Some(&copy))?;
            } else if std::fs::read_to_string(&label).is_ok_and(|p| p == project) {
                let used = label.metadata()?.modified()?;
                best = best.max(Some((used, copy)));
            }
        }
        let copy = match best {
            Some((_, copy)) => copy,
            None => (0..)
                .map(|n| root.join(n.to_string()))
                .find(|path| !path.exists())
                .ok_or("no free folder name")?,
        };
        std::fs::create_dir_all(&copy)?;
        std::fs::write(copy.join("project"), project)?;
        Ok(copy)
    }

    /// Results too large to send. The time keeps them apart when a new database reuses job numbers.
    fn kept(&self, (job, attempt): Attempt) -> Res<PathBuf> {
        let root = self.dir.join("kept");
        std::fs::create_dir_all(&root)?;
        for old in entries(&root)? {
            if older_than(&old, self.settings.num("keep_days")?, self.scale) {
                self.throw_away(Some(&old))?;
            }
        }
        Ok(root.join(format!("{job}-{attempt}-{}", wire::now_ms(1))))
    }

    fn start(&mut self, attempt: Attempt, job: &Value) -> Res<()> {
        let log = File::options()
            .create(true)
            .append(true)
            .open(self.log(attempt))?;
        let copy = self.free_copy(
            job["project"]
                .as_str()
                .ok_or("coordinator sent no project")?,
        )?;
        let mut order = job.clone();
        order["machine"] = self.name.clone().into();
        order["copy"] = copy.display().to_string().into();
        order["kept"] = self.kept(attempt)?.display().to_string().into();
        std::fs::write(self.file(attempt, "order"), order.to_string())?;
        let booked = |kind: &str| {
            job["booked"][kind]
                .as_u64()
                .ok_or(format!("coordinator sent no {kind}"))
        };
        let owner = worker_unit(&self.name);
        let child = Command::new("systemd-run")
            .args(["--user", "--scope", "--quiet"])
            .args([
                "--property=MemorySwapMax=0",
                "--property=OOMPolicy=continue",
            ])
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
            .arg(format!("/proc/{}/exe", std::process::id()))
            .arg("job")
            .arg(self.file(attempt, "order"))
            .arg(self.file(attempt, "report"))
            .env("POOL_JOB", attempt.0.to_string())
            .env("POOL_ATTEMPT", attempt.1.to_string())
            .stdin(Stdio::null())
            .stdout(log.try_clone()?)
            .stderr(log)
            .process_group(0)
            .spawn()?;
        println!("job {} attempt {}: started", attempt.0, attempt.1);
        self.running.insert(attempt, child);
        self.copies.insert(attempt, copy);
        Ok(())
    }

    /// Sends the next piece of an attempt's output. False when there is no more for now.
    fn send_output(&mut self, attempt: Attempt) -> Res<bool> {
        let at = self.sent.get(&attempt).copied().unwrap_or(0);
        let mut bytes = Vec::new();
        if let Ok(mut file) = File::open(self.log(attempt)) {
            let read = file.seek(SeekFrom::Start(at));
            if let Err(e) = read.and_then(|_| file.take(OUTPUT_BYTES).read_to_end(&mut bytes)) {
                println!(
                    "job {} attempt {}: output not read: {e}",
                    attempt.0, attempt.1
                );
                return Ok(false);
            }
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
                !self.ready.is_empty()
                    || self.news.load(Ordering::Relaxed)
                    || t.elapsed(self.scale)? >= self.setting("heartbeat")?
            }
            None => true,
        })
    }

    fn forget_output(&mut self, attempt: Attempt) {
        self.sent.remove(&attempt);
        for kind in ["log", "order", "report"] {
            let _ = std::fs::remove_file(self.file(attempt, kind));
        }
    }

    fn report(&mut self, kind: &str, attempt: Attempt, mut report: Value) {
        report["do"] = kind.into();
        report["worker"] = self.name.clone().into();
        report["job"] = attempt.0.into();
        report["attempt"] = attempt.1.into();
        self.reports.push_back((attempt, report));
    }

    fn collect_finished(&mut self) -> Res<()> {
        let mut finished = Vec::new();
        for (attempt, child) in &mut self.running {
            if child.try_wait()?.is_some() {
                finished.push(*attempt);
            }
        }
        for attempt in finished {
            self.stop(vec![attempt])?;
            let left = std::fs::read_to_string(self.file(attempt, "report"));
            let mut report = left
                .ok()
                .and_then(|text| serde_json::from_str::<Value>(&text).ok())
                .unwrap_or(json!({"exit": null}));
            let finished = report["exit"].is_i64() || report["out_of_memory"] == true;
            if report["exit"].is_null() {
                report["exit"] = (-1).into();
            }
            self.report(if finished { "complete" } else { "fail" }, attempt, report);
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
        self.copies.clear();
        self.reports.clear();
        self.ready.clear();
        self.ended.clear();
        self.sent.clear();
        let attempts = self.dir.join("attempts");
        if attempts.exists() {
            std::fs::remove_dir_all(&attempts)?;
        }
        std::fs::create_dir_all(&attempts)?;
        self.throw_away(None)?;
        let mut request = json!({"do": "join", "joins": 0, "worker": self.name,
            "capacity": capacity(&self.settings, &self.name)?});
        let mut told = false;
        loop {
            tell_systemd("WATCHDOG=1")?;
            let owner = self.owner.load(Ordering::Relaxed);
            request["mode"] = if owner { "ownerBusy" } else { "up" }.into();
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
                    self.joined_with_owner = owner;
                    let note = if owner { ", its owner is here" } else { "" };
                    println!("worker {} joined{note}", self.name);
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
            lost.into_iter().for_each(|a| {
                self.report(
                    "fail",
                    a,
                    json!({"why": "its machine lost the coordinator"}),
                )
            });
            self.ready.clear();
        }
        Ok(())
    }

    fn send_new_output(&mut self) -> Contact {
        for attempt in self.running.keys().copied().collect::<Vec<_>>() {
            if self.send_output(attempt).is_err() {
                return Contact::Lost;
            }
        }
        Contact::Fine
    }

    fn send_reports(&mut self) -> Contact {
        while let Some((attempt, report)) = self.reports.front().cloned()
            && !self.refused
        {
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
                Err(e) if e.is::<Refused>() => {
                    println!(
                        "job {} attempt {}: report refused: {e}",
                        attempt.0, attempt.1
                    );
                    self.reports.rotate_left(1);
                    self.refused = true;
                    return Contact::Fine;
                }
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

    /// Processor use is only measured over a long enough time to mean something.
    fn measure_load(&mut self) -> Res<()> {
        let (busy, total) = wire::machine_time();
        if let Some((when, (busy_before, total_before))) = self.measured {
            if when.elapsed(self.scale)? < self.setting("heartbeat")? / 2 {
                return Ok(());
            }
            let percent = (busy - busy_before) * 100 / (total - total_before).max(1);
            self.load = json!({"busy_percent": percent, "ram_free_mb": memory_mb("MemAvailable:")?,
                "disk_free_mb": disk_free_mb(&self.dir)?});
        }
        self.measured = Some((Stamp::now()?, (busy, total)));
        Ok(())
    }

    fn heartbeat(&mut self) -> Res<Contact> {
        if !self.heartbeat_due()? {
            return Ok(Contact::Fine);
        }
        if let Err(e) = self.measure_load() {
            println!("load not measured: {e}");
            self.load = Value::Null;
        }
        let sent = Stamp::now()?;
        self.last_beat = Some(sent);
        self.refused = false;
        self.news.store(false, Ordering::Relaxed);
        let running: Vec<&Attempt> = self.running.keys().chain(self.ready.keys()).collect();
        let request =
            json!({"do": "renew", "worker": self.name, "running": running, "load": self.load});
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
                if let Err(e) = self.start(attempt, &job) {
                    println!("job {} attempt {}: {e}", attempt.0, attempt.1);
                    self.ended.insert(attempt);
                    let why = format!("could not start: {e}");
                    self.report("fail", attempt, json!({"exit": -1, "why": why}));
                }
            } else {
                self.ready.insert(attempt, job);
            }
        }
        Ok(())
    }

    fn work(&mut self) -> Res<()> {
        self.join()?;
        let (settings, name) = (self.settings.clone(), self.name.clone());
        let news = self.news.clone();
        std::thread::spawn(move || listen_for_news(settings, name, news));
        loop {
            sleep(POLL);
            tell_systemd("WATCHDOG=1")?;
            self.stop_if_lease_ran_out()?;
            self.collect_finished()?;
            if self.owner.load(Ordering::Relaxed) != self.joined_with_owner {
                self.join()?;
            }
            let contact = match self.send_new_output() {
                Contact::Fine => match self.send_reports() {
                    Contact::Fine => self.heartbeat()?,
                    other => other,
                },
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
    let owner = watch_for_owner(settings, name)?;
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
        copies: HashMap::new(),
        news: Arc::new(AtomicBool::new(false)),
        owner,
        joined_with_owner: false,
        load: Value::Null,
        measured: None,
        ended: HashSet::new(),
        sent: HashMap::new(),
        reports: VecDeque::new(),
        refused: false,
    }
    .work()
}
