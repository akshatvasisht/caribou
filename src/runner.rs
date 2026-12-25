use crate::code;
use crate::folder;
use crate::machine::{disk_free_mb, gpu_answers, measure};
use crate::progress::Progress;
use crate::protocol::{Measured, Order, Outcome, Report, Source};
use crate::wire::{MB, NOT_THE_COMMAND, Res, Settings};
use serde::{Deserialize, Serialize};
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

const NOT_FOUND: i32 = 127;
const NOT_RUNNABLE: i32 = 126;
/// SIGHUP, SIGINT, SIGKILL and SIGTERM. A program that ends by any other signal crashed by itself.
const FROM_OUTSIDE: [i32; 4] = [1, 2, 9, 15];
const CRASHED: i32 = 128;
const SAMPLE: Duration = Duration::from_millis(100);
/// When the machine runs out of memory, a job should die before the worker, which would take every job along.
const KILLED_FIRST: &str = "1000";
/// AMD's HIP reads it too, but takes an empty one for not set.
const NO_GPU: (&str, &str) = ("CUDA_VISIBLE_DEVICES", "-1");

pub struct Scope(PathBuf);

impl Scope {
    pub fn own() -> Res<Scope> {
        let text = std::fs::read_to_string("/proc/self/cgroup")?;
        let path = text.trim_end().strip_prefix("0::/").ok_or("no cgroup v2")?;
        Ok(Scope(Path::new("/sys/fs/cgroup").join(path)))
    }
    pub fn beside(&self, unit: &str) -> Scope {
        Scope(self.0.with_file_name(unit))
    }
    fn number(&self, file: &str, key: &str) -> u64 {
        std::fs::read_to_string(self.0.join(file))
            .ok()
            .and_then(|text| {
                let mut lines = text.lines().map(|l| l.split_once(' '));
                lines.find_map(|l| l.filter(|(k, _)| *k == key)?.1.parse().ok())
            })
            .unwrap_or(0)
    }
    /// Something was killed because the job reached its own limit, not because the machine was full.
    fn is_over_its_memory(&self) -> bool {
        ["oom", "oom_kill"]
            .iter()
            .all(|key| self.number("memory.events", key) > 0)
    }
    /// Without file caches, which the system takes back when memory is short.
    pub fn memory(&self) -> u64 {
        self.number("memory.stat", "anon") + self.number("memory.stat", "shmem")
    }
}

#[derive(Serialize, Deserialize)]
pub struct Errand {
    pub order: Order,
    pub worker: String,
    pub copy: PathBuf,
    pub trash: PathBuf,
    pub kept: PathBuf,
}

impl Outcome {
    /// One line, as a tool may print more than fits in a request, and then no report would ever arrive.
    pub fn failed(why: &str, measured: Measured) -> Outcome {
        Outcome::Fail {
            why: why.lines().next().unwrap_or_default().into(),
            lost: false,
            measured,
        }
    }
    pub fn lost() -> Outcome {
        Outcome::Fail {
            why: "its machine lost the coordinator".into(),
            lost: true,
            measured: Measured::default(),
        }
    }
}

/// As a shell counts it. Nothing if the command was killed.
fn exit_code(status: ExitStatus) -> Option<i64> {
    let crash = status.signal().filter(|s| !FROM_OUTSIDE.contains(s));
    let code = status.code().or(crash.map(|signal| CRASHED + signal));
    code.map(i64::from)
}

struct Runner {
    settings: Settings,
    errand: Errand,
    code: PathBuf,
}

impl Runner {
    fn empty(&self) -> Res<()> {
        if self.code.exists() {
            let old = folder::move_into(&self.code, &self.errand.trash)?;
            let _ = folder::delete(&old);
        }
        Ok(())
    }

    fn fetch(&self) -> Res<()> {
        let Some(source) = &self.errand.order.source else {
            self.empty()?;
            return Ok(std::fs::create_dir_all(&self.code)?);
        };
        let arrived = code::check_out(&self.settings, &self.code, source);
        arrived.or_else(|e| self.start_over(source, &e))
    }

    fn start_over(&self, source: &Source, why: &dyn std::fmt::Display) -> Res<()> {
        eprintln!("caribou: starting this copy afresh: {why}");
        let _ = std::fs::remove_file(self.errand.copy.join("ready"));
        self.empty()?;
        code::check_out(&self.settings, &self.code, source)
    }

    fn progress(&self) -> Option<Progress> {
        let paths = self.errand.order.source.as_ref()?.resume.clone();
        (!paths.is_empty()).then(|| Progress {
            settings: self.settings.clone(),
            code: self.code.clone(),
            paths,
            packed: self.errand.copy.join("progress.tar"),
            worker: self.errand.worker.clone(),
            attempt: (self.errand.order.job, self.errand.order.attempt),
        })
    }

    /// Python keeps what it prints to itself until it ends, and if it is killed that is lost.
    fn command(&self, words: &[&str], folder: &Path, hide_gpu: bool) -> Res<ExitStatus> {
        let (program, args) = words.split_first().ok_or("no command given")?;
        let status = Command::new(program)
            .args(args)
            .current_dir(folder)
            .env("T3CODE_PROJECT_ROOT", &self.errand.order.project)
            .env("T3CODE_WORKTREE_PATH", &self.code)
            .env("PYTHONUNBUFFERED", "1")
            .envs(hide_gpu.then_some(NO_GPU))
            .stdin(Stdio::null())
            .status();
        status.or_else(|e| {
            let machine = &self.errand.worker;
            eprintln!("caribou: {program} could not start on {machine}: {e}");
            let missing = e.kind() == std::io::ErrorKind::NotFound;
            Ok(ExitStatus::from_raw(
                (if missing { NOT_FOUND } else { NOT_RUNNABLE }) << 8,
            ))
        })
    }

    /// What it builds is used by later jobs too, which may book the GPU.
    fn set_up(&self) -> Res<bool> {
        let Some(source) = &self.errand.order.source else {
            return Ok(true);
        };
        let script = match code::setup_script(&self.code) {
            Ok(script) => script,
            Err(e) => {
                eprintln!("caribou: {e}");
                return Ok(false);
            }
        };
        let ready = self.errand.copy.join("ready");
        if std::fs::read_to_string(&ready).is_ok_and(|done| done == script) {
            return Ok(true);
        }
        let _ = std::fs::remove_file(&ready);
        if let Err(e) = code::start_afresh(&self.code) {
            self.start_over(source, &e)?;
        }
        let status = self.command(&["sh", "-c", &script], &self.code, false)?;
        if !status.success() {
            eprintln!(
                "caribou: the setup script in t3.json failed ({status}), so the command did not run"
            );
            return Ok(false);
        }
        std::fs::write(ready, script)?;
        Ok(true)
    }

    fn save_results(&self, all: &mut bool) -> Res<Option<String>> {
        let Some(source) = &self.errand.order.source else {
            return Ok(None);
        };
        let mut paths: Vec<&str> = source.out.iter().map(String::as_str).collect();
        paths.retain(|path| {
            if let Err(e) = folder::check_no_link_above(&self.code, path.as_ref()) {
                eprintln!("caribou: not brought back: {e}");
                *all = false;
                return false;
            }
            let made = self.code.join(path).symlink_metadata().is_ok();
            if !made {
                eprintln!("caribou: --out {path}: the command did not make it");
            }
            made
        });
        if paths.is_empty() {
            return Ok(None);
        }
        let mut total = 0;
        for path in &paths {
            let full = self.code.join(path);
            if full.is_dir() && folder::entries(&full).is_ok_and(|e| e.is_empty()) {
                eprintln!("caribou: --out {path}: an empty folder, which is not brought back");
            }
            total += measure(&full).0;
        }
        let why = if total / MB < self.settings.largest_transfer_mb {
            match code::send_results(&self.settings, &self.code, &paths) {
                Ok(commit) => return Ok(Some(commit)),
                Err(e) => format!("the results could not be sent ({e})"),
            }
        } else {
            format!("{} MB is too large to send", total / MB)
        };
        let kept = &self.errand.kept;
        for path in &paths {
            let to = kept.join(path);
            std::fs::create_dir_all(to.parent().ok_or("bad path")?)?;
            std::fs::rename(self.code.join(path), to)?;
        }
        let machine = &self.errand.worker;
        let kept = kept.display();
        Err(format!("{why}, so it stays on {machine} in {kept}").into())
    }

    fn blame_machine(&self, scope: &Scope, measured: Measured) -> Option<Outcome> {
        let gpu = self.errand.order.booked.vram_mb > 0;
        let reserve = self.settings.disk_reserve_mb;
        let full = disk_free_mb(&self.errand.copy).is_ok_and(|free| free < reserve);
        let why = if scope.number("memory.events", "oom_kill") > 0 {
            "its machine ran out of memory"
        } else if full {
            "its machine's disk is nearly full"
        } else if gpu && !gpu_answers() {
            "its machine's GPU does not answer"
        } else {
            return None;
        };
        Some(Outcome::failed(why, measured))
    }

    fn run(&self) -> Res<Outcome> {
        let scope = Arc::new(Scope::own()?);
        let peak = Arc::new(AtomicU64::new(0));
        let (sampled, scope_again) = (peak.clone(), scope.clone());
        std::thread::spawn(move || {
            loop {
                sampled.fetch_max(scope_again.memory(), Ordering::Relaxed);
                std::thread::sleep(SAMPLE);
            }
        });
        let progress = self.progress();
        progress.as_ref().map_or(Ok(()), Progress::clear)?;
        self.fetch()?;
        if !self.set_up()? {
            let killed = scope.is_over_its_memory();
            if !killed && let Some(blame) = self.blame_machine(&scope, Measured::default()) {
                return Ok(blame);
            }
            let exit = Some(NOT_THE_COMMAND.into());
            return Ok(self.outcome(exit, killed, None, Measured::default()));
        }
        let order = &self.errand.order;
        let inside = order.source.as_ref().map_or("", |s| &s.folder);
        let folder = self.code.join(inside);
        let words: Vec<&str> = order.command.iter().map(String::as_str).collect();

        std::fs::create_dir_all(&folder)?;
        let resumed = progress.as_ref().map_or(Ok(false), Progress::restore)?;
        if resumed {
            eprintln!("caribou: continuing from the progress saved by an earlier attempt");
        }
        if let Some(progress) = progress {
            std::thread::spawn(move || progress.keep_saving());
        }
        let (begun, cpu) = (Instant::now(), scope.number("cpu.stat", "usage_usec"));
        let status = self.command(&words, &folder, order.booked.vram_mb == 0)?;
        let run_ms = begun.elapsed().as_millis() as u64;
        let cpu_ms = (scope.number("cpu.stat", "usage_usec") - cpu) / 1000;
        let over = scope.is_over_its_memory();
        let killed = !status.success() && over;
        if over && !killed {
            eprintln!(
                "caribou: part of the command was stopped for using more memory than the {} MB booked, so its result \
                 may be incomplete: run it again with a higher --ram-mb",
                order.booked.ram_mb
            );
        }
        let least = if killed { order.booked.ram_mb } else { 0 };
        let measured = Measured {
            run_ms: (!resumed).then_some(run_ms),
            cpu_ms: Some(cpu_ms),
            peak_mb: Some(peak.load(Ordering::Relaxed).div_ceil(MB).max(least)),
        };

        if !status.success()
            && !killed
            && let Some(blame) = self.blame_machine(&scope, measured)
        {
            return Ok(blame);
        }
        let mut all = true;
        let result = self.save_results(&mut all).unwrap_or_else(|e| {
            eprintln!(
                "caribou: the command ended ({status}), but its results were not brought back: {e}"
            );
            all = false;
            None
        });
        let mut exit = exit_code(status);
        if exit == Some(0) && !all {
            exit = Some(NOT_THE_COMMAND.into());
        }
        Ok(self.outcome(exit, killed, result, measured))
    }

    fn outcome(
        &self,
        exit: Option<i64>,
        over_memory: bool,
        result: Option<String>,
        measured: Measured,
    ) -> Outcome {
        if over_memory {
            let booked = self.errand.order.booked.ram_mb;
            eprintln!(
                "caribou: stopped for using more memory than it booked ({booked} MB): run it again \
                 with a higher --ram-mb"
            );
        } else if exit.is_none() {
            return Outcome::failed("killed", measured);
        }
        Outcome::Complete(Report {
            exit: exit.filter(|_| !over_memory),
            result,
            measured,
        })
    }
}

/// What it leaves in `report` is how the worker learns it finished. Its output stays open for reading here too: if
/// the worker dies, a command that prints would else be stopped by a signal and taken for one that failed.
pub fn run(settings: &Settings, order: &Path, report: &Path) -> Res<()> {
    let _reader = std::fs::File::open("/proc/self/fd/1")?;
    std::fs::write("/proc/self/oom_score_adj", KILLED_FIRST)?;
    let errand: Errand = serde_json::from_str(&std::fs::read_to_string(order)?)?;
    let runner = Runner {
        settings: settings.clone(),
        code: errand.copy.join("code"),
        errand,
    };
    let done = runner.run().unwrap_or_else(|e| {
        let why = format!("could not finish: {e}");
        eprintln!("caribou: {why}");
        Outcome::failed(&why, Measured::default())
    });
    let partial = report.with_extension("partial");
    std::fs::write(&partial, serde_json::to_string(&done)?)?;
    Ok(std::fs::rename(partial, report)?)
}
