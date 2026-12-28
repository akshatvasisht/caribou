use crate::code;
use crate::folder;
use crate::machine::{
    can_read, disk_free_mb, largest_gpu_mb, machine_time, memory_mb, owner_is_here, speed,
};
use crate::protocol::{
    Amounts, Ask, Assigned, Attempt, Config, Ended, Heard, InPool, Join, Joined, Measured, Mode,
    News, Order, Outcome, Output, Renew, Usage,
};
use crate::runner::{Errand, Scope};
use crate::service::{self, running_units, still_alive, systemctl, tell_systemd};
use crate::wire::{self, MB, OUTPUT_BYTES, Refused, Res, SETTINGS_VARIABLE, Settings, Stamp};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, TryRecvError};
use std::thread::{self, Thread, park_timeout, sleep};
use std::time::{Duration, Instant, SystemTime};

const POLL: Duration = Duration::from_millis(100);
const OWNER_POLL: Duration = Duration::from_secs(1);
const MAX_CPU_WEIGHT: u64 = 10_000;
const LAST_OUTPUT: Duration = Duration::from_secs(1);

struct Worker {
    name: String,
    settings: Settings,
    dir: PathBuf,
    scale: u64,
    config: Config,
    lease: Stamp,
    last_beat: Option<Stamp>,
    ready: HashSet<Attempt>,
    running: HashMap<Attempt, Running>,
    news: Arc<AtomicBool>,
    load: Option<Usage>,
    measured: Option<(Stamp, (u64, u64))>,
    owner: Option<(bool, Instant)>,
    joined_with_owner: bool,
    ended: HashSet<Attempt>,
    sent: HashMap<Attempt, u64>,
    round: Instant,
    more_output: bool,
    /// Halved each time one is not answered, since a slow link must pass it before the request times out.
    piece: u64,
    reports: VecDeque<Ended>,
    refused: bool,
    unanswered: bool,
}

struct Running {
    lease: u64,
    child: Child,
    copy: PathBuf,
    /// Closes with the output, which `child` holds open until it ends.
    writing: Receiver<()>,
}

impl Running {
    fn has_ended(&mut self) -> bool {
        self.writing.try_recv() == Err(TryRecvError::Disconnected)
            || !matches!(self.child.try_wait(), Ok(None))
    }
}

enum Trouble {
    NoAnswer,
    Refused,
    Rejoin,
    Broken(Box<dyn std::error::Error + Send + Sync>),
}

impl<E: Into<Box<dyn std::error::Error + Send + Sync>>> From<E> for Trouble {
    fn from(e: E) -> Trouble {
        Trouble::Broken(e.into())
    }
}

/// A size given in the settings is not measured: asking a busy GPU can take seconds.
fn capacity(settings: &Settings, name: &str) -> Res<Amounts> {
    let own = settings.machines.get(name).cloned().unwrap_or_default();
    let all = std::thread::available_parallelism()?.get() as u64;
    let free = memory_mb("MemTotal:")?.saturating_sub(settings.ram_reserve_mb);
    let cores = own.cores.unwrap_or(all);
    Ok(Amounts {
        cores,
        ram_mb: own.ram_mb.unwrap_or(free),
        vram_mb: own.vram_mb.map_or_else(largest_gpu_mb, Ok)?,
        local: cores,
    })
}

fn older_than(path: &Path, days: u64, scale: u64) -> bool {
    let changed = path.metadata().and_then(|m| m.modified());
    let age = changed.map(|t| SystemTime::now().duration_since(t).unwrap_or_default());
    age.is_ok_and(|age| age.as_millis() as u64 * scale >= days * wire::DAY_MS)
}

fn first_look(settings: &Settings, name: &str) -> Res<Option<(bool, Instant)>> {
    match settings.machines.get(name) {
        Some(own) if own.yields_to_owner => Ok(Some((owner_is_here(settings)?, Instant::now()))),
        _ => Ok(None),
    }
}

/// Looks for paths here because a dead network disk can take seconds to answer, and heartbeats cannot wait.
/// After no answer any answer is news: a coordinator that was away gives no work to a machine it has not heard.
fn listen_for_news(settings: Settings, worker: String, news: Arc<AtomicBool>, main: Thread) {
    let mut ask = News {
        worker,
        seen: None,
        paths: BTreeMap::new(),
    };
    loop {
        match wire::call(&settings, &ask) {
            Ok(Heard { seen, look_for }) => {
                if ask.seen.as_ref() != Some(&seen) {
                    ask.seen = Some(seen);
                    news.store(true, Ordering::Relaxed);
                    main.unpark();
                }
                let looked = look_for.into_iter().map(|path| (can_read(&path), path));
                ask.paths = looked.map(|(there, path)| (path, there)).collect();
            }
            Err(_) => {
                ask.seen = None;
                sleep(settings.pause());
            }
        }
    }
}

/// Keeps what fits, and of the rest only the end, where a command says what went wrong.
fn keep_both_ends(mut output: impl Read, log: &mut File, most: u64) -> std::io::Result<()> {
    if std::io::copy(&mut output.by_ref().take(most), log)? < most {
        return Ok(());
    }
    writeln!(
        log,
        "\ncaribou: the output is over {most} bytes, so of the rest only the end is kept"
    )?;
    let mut end = Vec::new();
    while output.by_ref().take(OUTPUT_BYTES).read_to_end(&mut end)? > 0 {
        end.drain(..end.len().saturating_sub(OUTPUT_BYTES as usize));
    }
    log.write_all(&end)
}

fn worker_unit(name: &str) -> String {
    format!("caribouworker-{name}.service")
}

impl Worker {
    fn new(settings: Settings, name: &str) -> Res<Worker> {
        Ok(Worker {
            name: name.into(),
            dir: settings.data.join(name),
            scale: settings.time_scale.get(),
            settings,
            config: Config::default(),
            lease: Stamp::now()?,
            last_beat: None,
            ready: HashSet::new(),
            running: HashMap::new(),
            news: Arc::new(AtomicBool::new(false)),
            owner: None,
            joined_with_owner: false,
            load: None,
            measured: None,
            ended: HashSet::new(),
            sent: HashMap::new(),
            round: Instant::now(),
            more_output: false,
            piece: OUTPUT_BYTES,
            reports: VecDeque::new(),
            refused: false,
            unanswered: false,
        })
    }

    fn unit(&self, (job, attempt): Attempt) -> String {
        format!("caribou-{}-{job}-{attempt}.scope", self.name)
    }
    fn file(&self, (job, attempt): Attempt, kind: &str) -> PathBuf {
        self.dir.join(format!("attempts/{job}-{attempt}.{kind}"))
    }
    fn log(&self, attempt: Attempt) -> PathBuf {
        self.file(attempt, "log")
    }
    fn owner_is_here(&mut self) -> bool {
        let Some((here, asked)) = &mut self.owner else {
            return false;
        };
        if asked.elapsed() >= OWNER_POLL {
            *here = owner_is_here(&self.settings).unwrap_or(*here);
            *asked = Instant::now();
        }
        *here
    }

    fn ask<T, A: Ask<Reply = InPool<T>>>(&mut self, request: &A) -> Result<T, Trouble> {
        let said = wire::call(&self.settings, request).map_err(|e| {
            wire::say_once(
                &mut self.unanswered,
                &format!("no answer, still trying: {e}"),
            );
            if e.is::<Refused>() {
                Trouble::Refused
            } else {
                Trouble::NoAnswer
            }
        })?;
        self.unanswered = false;
        said.ok_or(Trouble::Rejoin)
    }

    fn wait_to_retry(&self) {
        sleep(self.settings.pause());
    }

    /// Leaves most of `stopTime` for the one request that may be timing out when the lease ends.
    fn grace(&self) -> Duration {
        Duration::from_millis(self.config.stop_time / self.scale / 3)
    }

    /// A job so new that it has no unit yet is killed, and then looked for again.
    fn stop_units(patterns: &[String], mut starting: Vec<Child>) -> Res<()> {
        loop {
            let units = running_units(patterns)?;
            if units.is_empty() && starting.is_empty() {
                return Ok(());
            }
            if !units.is_empty() {
                let units = units.iter().map(String::as_str);
                systemctl(&["stop"].into_iter().chain(units).collect::<Vec<_>>())?;
            }
            for mut child in starting.drain(..) {
                child.kill()?;
                child.wait()?;
            }
        }
    }

    /// What a job left is read first, since one that is stopped here may still write that it was killed.
    fn stop(
        &mut self,
        which: impl Fn(&Attempt, &mut Running) -> bool,
    ) -> Res<Vec<(Attempt, Option<Outcome>)>> {
        let (mut attempts, mut children, mut writing) = (Vec::new(), Vec::new(), Vec::new());
        for (attempt, mut job) in self.running.extract_if(which) {
            let how = if job.has_ended() { "ended" } else { "stopping" };
            println!("job {} attempt {}: {how}", attempt.0, attempt.1);
            attempts.push(attempt);
            children.push(job.child);
            writing.push(job.writing);
        }
        if attempts.is_empty() {
            return Ok(Vec::new());
        }
        let left: Vec<_> = attempts.iter().map(|a| self.outcome(*a)).collect();
        self.ended.extend(&attempts);
        let names: Vec<String> = attempts.iter().map(|a| self.unit(*a)).collect();
        Worker::stop_units(&names, children)?;
        let begun = Instant::now();
        for output in writing {
            let _ = output.recv_timeout(LAST_OUTPUT.saturating_sub(begun.elapsed()));
        }
        Ok(attempts.into_iter().zip(left).collect())
    }

    fn trash(&self) -> PathBuf {
        self.dir.join("trash")
    }

    /// Deleting can take minutes, so the main loop only moves the folder out of the way.
    fn throw_away(&self, path: Option<&Path>) -> Res<()> {
        let trash = self.trash();
        std::fs::create_dir_all(&trash)?;
        if let Some(path) = path {
            folder::move_into(path, &trash)?;
        }
        std::thread::spawn(move || {
            for old in folder::entries(&trash).unwrap_or_default() {
                let _ = folder::delete(&old);
            }
        });
        Ok(())
    }

    fn copies(&self) -> PathBuf {
        self.dir.join("copies")
    }

    fn unused_copies_oldest_first(&self) -> Res<Vec<PathBuf>> {
        let mut copies = folder::entries(&self.copies())?;
        copies.retain(|copy| !self.running.values().any(|job| job.copy == *copy));
        let used = |copy: &PathBuf| {
            copy.join("project")
                .metadata()
                .and_then(|m| m.modified())
                .ok()
        };
        copies.sort_by_cached_key(used);
        Ok(copies)
    }

    fn delete_old(&self) -> Res<()> {
        for copy in self.unused_copies_oldest_first()? {
            let days = self.settings.keep_unused_copies_days;
            if older_than(&copy.join("project"), days, self.scale) {
                self.throw_away(Some(&copy))?;
            }
        }
        for old in folder::entries(&self.kept())? {
            if older_than(&old, self.settings.keep_results_days, self.scale) {
                self.throw_away(Some(&old))?;
            }
        }
        Ok(())
    }

    /// Rather the one that this worktree used last, where less has to be built again.
    fn free_copy(&self, order: &Order) -> Res<PathBuf> {
        let root = self.copies();
        let worktree = order.source.as_ref().map(|source| &source.top);
        let own = format!("{}\n{worktree:?}", order.project);
        let label =
            |copy: &PathBuf| std::fs::read_to_string(copy.join("project")).unwrap_or_default();
        let mut copies = self.unused_copies_oldest_first()?;
        copies.retain(|copy| label(copy).lines().next() == Some(&order.project));
        let copy = match copies.into_iter().max_by_key(|copy| label(copy) == own) {
            Some(copy) => copy,
            None => (0..)
                .map(|n| root.join(n.to_string()))
                .find(|path| !path.exists())
                .ok_or("no free folder name")?,
        };
        std::fs::create_dir_all(&copy)?;
        std::fs::write(copy.join("project"), own)?;
        Ok(copy)
    }

    fn kept(&self) -> PathBuf {
        self.dir.join("kept")
    }

    fn start(&mut self, order: Order) -> Res<()> {
        let attempt = (order.job, order.attempt);
        let mut log = File::options()
            .create(true)
            .append(true)
            .open(self.log(attempt))?;
        let copy = self.free_copy(&order)?;
        let booked = order.booked.clone();
        let lease = order.lease;
        let errand = Errand {
            order,
            worker: self.name.clone(),
            copy: copy.clone(),
            trash: self.trash(),
            kept: self.kept().join(format!("{}-{}", attempt.0, attempt.1)),
        };
        let errand = serde_json::to_string(&errand)?;
        std::fs::write(self.file(attempt, "order"), errand)?;
        let owner = worker_unit(&self.name);
        let (mut output, input) = std::io::pipe()?;
        let child = Command::new("systemd-run")
            .args(["--user", "--scope", "--quiet", "--collect"])
            .args([
                "--property=MemorySwapMax=0",
                "--property=OOMPolicy=continue",
            ])
            .arg(format!("--unit={}", self.unit(attempt)))
            .arg(format!("--property=MemoryMax={}M", booked.ram_mb))
            .arg(format!(
                "--property=CPUWeight={}",
                (booked.cores * 100).min(MAX_CPU_WEIGHT)
            ))
            .arg(format!("--property=BindsTo={owner}"))
            .arg(format!(
                "--property=TimeoutStopSec={}ms",
                self.grace().as_millis()
            ))
            .arg("--")
            .arg(format!("/proc/{}/exe", std::process::id()))
            .arg("job")
            .arg(self.file(attempt, "order"))
            .arg(self.file(attempt, "report"))
            .envs(
                self.settings
                    .file
                    .iter()
                    .map(|file| (SETTINGS_VARIABLE, file)),
            )
            .env("CARIBOU_JOB", attempt.0.to_string())
            .env("CARIBOU_ATTEMPT", attempt.1.to_string())
            .stdin(Stdio::null())
            .stdout(input.try_clone()?)
            .stderr(input)
            .process_group(0)
            .spawn()?;
        println!("job {} attempt {}: started", attempt.0, attempt.1);
        let most = self.settings.largest_transfer_mb * MB;
        let (written, writing) = mpsc::channel();
        let main = thread::current();
        thread::spawn(move || {
            if let Err(e) = keep_both_ends(&mut output, &mut log, most) {
                println!("job {} attempt {}: output lost: {e}", attempt.0, attempt.1);
            }
            let _ = std::io::copy(&mut output, &mut std::io::sink());
            drop(written);
            main.unpark();
        });
        let job = Running {
            lease,
            child,
            copy,
            writing,
        };
        self.running.insert(attempt, job);
        Ok(())
    }

    /// Sends the next piece of an attempt's output. True if it was full, so there may be more.
    fn send_output(&mut self, attempt: Attempt) -> Result<bool, Trouble> {
        let at = self.sent.get(&attempt).copied().unwrap_or(0);
        let mut bytes = Vec::new();
        if let Ok(mut file) = File::open(self.log(attempt)) {
            let read = file.seek(SeekFrom::Start(at));
            if let Err(e) = read.and_then(|_| file.take(self.piece).read_to_end(&mut bytes)) {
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
        let full = bytes.len() as u64 == self.piece;
        let text = wire::bytes_to_text(&bytes);
        let output = Output {
            worker: self.name.clone(),
            job: attempt.0,
            attempt: attempt.1,
            at,
            text,
        };
        let stored = self.ask(&output);
        self.piece = match stored {
            Err(Trouble::NoAnswer) => (self.piece / 2).max(1),
            _ => (self.piece * 2).min(OUTPUT_BYTES),
        };
        self.refused = stored?.later;
        if self.refused {
            return Ok(false);
        }
        self.sent.insert(attempt, at + bytes.len() as u64);
        Ok(full)
    }

    /// False when it stopped early because a heartbeat is due.
    fn send_rest_of_output(&mut self, attempt: Attempt) -> Result<bool, Trouble> {
        while self.send_output(attempt)? {
            still_alive()?;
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
                    || t.elapsed(self.scale)? >= self.config.heartbeat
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

    fn report(&mut self, (job, attempt): Attempt, outcome: Outcome) {
        self.reports.push_back(Ended {
            worker: self.name.clone(),
            job,
            attempt,
            outcome,
        });
    }

    fn outcome(&self, attempt: Attempt) -> Option<Outcome> {
        let left = std::fs::read_to_string(self.file(attempt, "report"));
        serde_json::from_str(&left.ok()?).ok()
    }

    fn collect_finished(&mut self) -> Res<()> {
        for (attempt, outcome) in self.stop(|_, job| job.has_ended())? {
            let killed =
                || Outcome::failed("killed, or Caribou did not start it", Measured::default());
            self.report(attempt, outcome.unwrap_or_else(killed));
        }
        Ok(())
    }

    /// What an earlier worker had no time to report.
    fn find_reports(&mut self) -> Res<()> {
        for file in folder::entries(&self.dir.join("attempts"))? {
            let name = file
                .file_stem()
                .and_then(|name| name.to_str()?.split_once('-'));
            if file.extension().is_some_and(|kind| kind == "report")
                && let Some((job, attempt)) = name
                && let attempt = (job.parse()?, attempt.parse()?)
                && let Some(outcome) = self.outcome(attempt)
            {
                self.report(attempt, outcome);
            }
        }
        Ok(())
    }

    fn send_all_reports(&mut self) -> Result<(), Trouble> {
        self.refused = false;
        while !self.reports.is_empty() && !self.refused {
            still_alive()?;
            self.send_reports(true)?;
        }
        Ok(())
    }

    /// Joining takes back everything on this machine, and with it what finished but was not reported. This can take
    /// longer than systemd waits for a program to be ready.
    fn send_last_reports(&mut self) -> Res<()> {
        if !self.reports.is_empty() {
            tell_systemd("READY=1\nSTATUS=and sending what had finished before")?;
        }
        loop {
            let refused = match self.send_all_reports() {
                Err(Trouble::NoAnswer) => false,
                Err(Trouble::Refused) => true,
                Ok(()) if self.refused => true,
                Ok(()) | Err(Trouble::Rejoin) => return Ok(()),
                Err(Trouble::Broken(e)) => return Err(e),
            };
            if refused && self.lease.elapsed(self.scale)? >= self.config.worker_lease {
                return Ok(());
            }
            still_alive()?;
            self.wait_to_retry();
        }
    }

    /// The coordinator then takes every earlier attempt back.
    fn join(&mut self) -> Res<()> {
        for (attempt, outcome) in self.stop(|_, _| true)? {
            if let Some(outcome) = outcome {
                self.report(attempt, outcome);
            }
        }
        let all = format!("caribou-{}-*.scope", self.name);
        Worker::stop_units(&[all], Vec::new())?;
        self.send_last_reports()?;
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
        let mut request = Join {
            worker: self.name.clone(),
            joins: 0,
            capacity: capacity(&self.settings, &self.name)?,
            mode: Mode::Up,
            speed: speed(),
        };
        let mut told = false;
        loop {
            still_alive()?;
            let owner = self.owner_is_here();
            request.mode = if owner { Mode::OwnerBusy } else { Mode::Up };
            match wire::call(&self.settings, &request) {
                Ok(Joined::Again { joins }) => {
                    request.joins = joins;
                    continue;
                }
                Ok(Joined::Yes { config }) => {
                    self.config = config;
                    self.lease = Stamp::now()?;
                    self.last_beat = None;
                    self.joined_with_owner = owner;
                    let note = if owner { ", its owner is here" } else { "" };
                    println!("worker {} joined{note}", self.name);
                    return service::ready("and joined", self.config.hang_limit / self.scale);
                }
                Err(e) => {
                    let why = format!("waiting to join: {e}");
                    wire::say_once(&mut told, &why);
                    tell_systemd(&format!("READY=1\nSTATUS=and {why}"))?;
                }
            }
            self.wait_to_retry();
        }
    }

    fn stop_if_lease_ran_out(&mut self) -> Res<()> {
        let silent = self.lease.elapsed(self.scale)?;
        for (attempt, outcome) in self.stop(|_, job| silent >= job.lease)? {
            self.report(attempt, outcome.unwrap_or_else(Outcome::lost));
        }
        Ok(())
    }

    /// The heartbeat goes first when it is due, as output may be too much for a slow link. Output waits for a pause, or a
    /// job that prints steadily costs a request for every few bytes.
    fn talk(&mut self) -> Result<(), Trouble> {
        self.heartbeat()?;
        self.send_reports(false)?;
        if std::mem::take(&mut self.more_output) || self.round.elapsed() >= self.settings.pause() {
            self.round = Instant::now();
            for attempt in self.running.keys().copied().collect::<Vec<_>>() {
                if !self.refused && !self.heartbeat_due()? {
                    self.more_output |= self.send_output(attempt)?;
                }
            }
        }
        self.heartbeat()
    }

    /// A report waits until its output is stored, but not if a join comes next, which takes back what is not reported.
    fn send_reports(&mut self, joining: bool) -> Result<(), Trouble> {
        while let Some(report) = self.reports.front().cloned()
            && !self.refused
        {
            let attempt = (report.job, report.attempt);
            let sent = self.send_rest_of_output(attempt)?;
            if self.refused && joining {
                println!(
                    "job {} attempt {}: the rest of its output is lost: the coordinator cannot store it now",
                    attempt.0, attempt.1
                );
                self.refused = false;
            }
            if !sent || self.refused {
                self.reports.rotate_left(1);
                return Ok(());
            }
            match wire::call(&self.settings, &report) {
                Ok(None) => return Err(Trouble::Rejoin),
                Err(e) if e.is::<Refused>() => {
                    println!(
                        "job {} attempt {}: report refused: {e}",
                        attempt.0, attempt.1
                    );
                    self.reports.rotate_left(1);
                    self.refused = true;
                }
                Ok(Some(_)) => {
                    self.forget_output(attempt);
                    self.reports.pop_front();
                    self.last_beat = None;
                }
                Err(_) => return Err(Trouble::NoAnswer),
            }
        }
        Ok(())
    }

    fn measure_load(&mut self) -> Res<()> {
        let (busy, total) = machine_time();
        if let Some((when, (busy_before, total_before))) = self.measured {
            if when.elapsed(self.scale)? < self.config.heartbeat / 2 {
                return Ok(());
            }
            let percent = (busy - busy_before) * 100 / (total - total_before).max(1);
            let free = disk_free_mb(&self.dir)?;
            let own = Scope::own()?;
            let jobs = self
                .running
                .keys()
                .map(|a| own.beside(&self.unit(*a)).memory());
            self.load = Some(Usage {
                busy_percent: percent,
                ram_for_jobs_mb: memory_mb("MemAvailable:")? + jobs.sum::<u64>() / MB,
                disk_free_mb: free,
            });
            self.delete_old()?;
            if free < self.settings.disk_reserve_mb
                && let Some(copy) = self.unused_copies_oldest_first()?.first()
            {
                println!("only {free} MB of disk is free, so an unused copy is deleted");
                self.throw_away(Some(copy))?;
            }
        }
        self.measured = Some((Stamp::now()?, (busy, total)));
        Ok(())
    }

    fn heartbeat(&mut self) -> Result<(), Trouble> {
        if !self.heartbeat_due()? {
            return Ok(());
        }
        if let Err(e) = self.measure_load() {
            println!("load not measured: {e}");
            self.load = None;
        }
        let sent = Stamp::now()?;
        self.last_beat = Some(sent);
        self.refused = false;
        self.news.store(false, Ordering::Relaxed);
        let waiting = self.reports.iter().map(|r| (r.job, r.attempt));
        let held = self.running.keys().chain(&self.ready).copied();
        let renew = Renew {
            worker: self.name.clone(),
            running: held.chain(waiting).collect(),
            load: self.load.clone(),
        };
        let assigned = self.ask(&renew)?;
        self.lease = sent;
        Ok(self.follow(assigned)?)
    }

    fn follow(&mut self, assigned: Assigned) -> Res<()> {
        let orders = assigned.jobs.into_iter();
        let wanted: HashMap<Attempt, Order> = orders.map(|o| ((o.job, o.attempt), o)).collect();
        for (attempt, outcome) in self.stop(|a, _| !wanted.contains_key(a))? {
            self.report(attempt, outcome.unwrap_or_else(Outcome::lost));
        }
        let listed = std::mem::take(&mut self.ready);
        for (attempt, order) in wanted {
            if let Some(job) = self.running.get_mut(&attempt) {
                job.lease = order.lease;
                continue;
            }
            if self.ended.contains(&attempt) {
                continue;
            }
            if listed.contains(&attempt) && self.lease.elapsed(self.scale)? < order.lease {
                if let Err(e) = self.start(order) {
                    println!("job {} attempt {}: {e}", attempt.0, attempt.1);
                    self.ended.insert(attempt);
                    let why = format!("could not start: {e}");
                    self.report(attempt, Outcome::failed(&why, Measured::default()));
                }
            } else {
                self.ready.insert(attempt);
            }
        }
        Ok(())
    }

    fn work(&mut self) -> Res<()> {
        self.join()?;
        let (settings, name) = (self.settings.clone(), self.name.clone());
        let news = self.news.clone();
        let main = thread::current();
        thread::spawn(move || listen_for_news(settings, name, news, main));
        loop {
            if self.ready.is_empty() && !self.more_output {
                let idle = self.running.is_empty() && self.reports.is_empty();
                park_timeout(if idle {
                    self.settings.pause().max(POLL)
                } else {
                    POLL
                });
            }
            still_alive()?;
            self.stop_if_lease_ran_out()?;
            self.collect_finished()?;
            if self.owner_is_here() != self.joined_with_owner {
                self.join()?;
            }
            match self.talk() {
                Ok(()) => {}
                Err(Trouble::NoAnswer | Trouble::Refused) => self.wait_to_retry(),
                Err(Trouble::Rejoin) => self.join()?,
                Err(Trouble::Broken(e)) => return Err(e),
            }
        }
    }
}

/// systemd runs this when the worker has ended. If someone stopped it, what finished is reported, and its
/// other jobs can start elsewhere at once and need not wait for the lease to end. If a report is left they do wait,
/// since the next worker may still send it.
pub fn goodbye(settings: &Settings, name: &str) -> Res<()> {
    if std::env::var("SERVICE_RESULT").as_deref() != Ok("success") {
        return Ok(());
    }
    let mut worker = Worker::new(settings.clone(), name)?;
    worker.find_reports()?;
    Worker::stop_units(&[format!("caribou-{name}-*.scope")], Vec::new())?;
    if let Err(Trouble::Broken(e)) = worker.send_all_reports() {
        println!("reports not sent: {e}");
    }
    if !worker.reports.is_empty() {
        return Ok(());
    }
    let mut request = Join {
        worker: name.into(),
        joins: 0,
        capacity: capacity(settings, name)?,
        mode: Mode::OwnerBusy,
        speed: speed(),
    };
    while let Joined::Again { joins } = wire::call(settings, &request)? {
        request.joins = joins;
    }
    Ok(())
}

/// Jobs read the settings their worker started with, so that a mistake in the file fails none of them.
fn keep_settings(settings: &Settings, dir: &Path) -> Res<Settings> {
    let file = dir.join("settings.json");
    match &settings.file {
        Some(own) => std::fs::copy(own, &file).map(drop)?,
        None => std::fs::write(&file, "{}")?,
    }
    Ok(Settings {
        file: Some(file),
        ..settings.clone()
    })
}

/// As the coordinator names a machine from its Tailscale name.
fn own_name() -> Res<String> {
    let host = std::fs::read_to_string("/proc/sys/kernel/hostname")?.to_lowercase();
    let first = host.trim_end().split('.').next().unwrap_or("");
    Ok(first.replace('-', "_"))
}

pub fn run(settings: &Settings, name: Option<String>) -> Res<()> {
    let name = &*name.map_or_else(own_name, Ok)?;
    if name.is_empty()
        || !name
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
    {
        return Err(format!(
            "{name:?}: a worker name may only have lowercase letters, digits and _"
        )
        .into());
    }
    code::check_git()?;
    let unit = worker_unit(name);
    if !std::fs::read_to_string("/proc/self/cgroup")?
        .trim_end()
        .ends_with(&format!("/{unit}"))
    {
        let me = std::env::current_exe()?.display().to_string();
        let last = format!("ExecStopPost={} goodbye {name}", service::quoted(&me));
        return service::start(settings, &unit, &["worker", name], &last);
    }
    let dir = settings.data.join(name);
    folder::make_private(&dir)?;
    std::fs::create_dir_all(dir.join("copies"))?;
    std::fs::create_dir_all(dir.join("attempts"))?;
    std::fs::create_dir_all(dir.join("kept"))?;
    let settings = keep_settings(settings, &dir)?;
    let owner = first_look(&settings, name)?;
    let mut worker = Worker::new(settings, name)?;
    worker.owner = owner;
    worker.find_reports()?;
    worker.work()
}
