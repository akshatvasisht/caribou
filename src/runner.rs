use crate::code;
use crate::folder;
use crate::machine::{disk_free_mb, gpu_answers, machine_time, measure};
use crate::progress::Progress;
use crate::wire::{MB, NOT_THE_COMMAND, Res, Settings};
use serde_json::{Value, json};
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant, SystemTime};

const NOT_FOUND: i32 = 127;
const NOT_RUNNABLE: i32 = 126;
const SAMPLE: Duration = Duration::from_millis(100);

struct Scope(PathBuf);

impl Scope {
    fn own() -> Res<Scope> {
        let text = std::fs::read_to_string("/proc/self/cgroup")?;
        let path = text.trim_end().strip_prefix("0::/").ok_or("no cgroup v2")?;
        Ok(Scope(Path::new("/sys/fs/cgroup").join(path)))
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
    /// Without file caches, which the system takes back when memory is short.
    fn memory(&self) -> u64 {
        self.number("memory.stat", "anon") + self.number("memory.stat", "shmem")
    }
}

struct Runner {
    settings: Settings,
    job: Value,
    copy: PathBuf,
    code: PathBuf,
}

impl Runner {
    fn text(&self, key: &str) -> Res<&str> {
        self.job[key]
            .as_str()
            .ok_or(format!("the job has no {key}").into())
    }

    fn empty(&self) -> Res<()> {
        if self.code.exists() {
            let old = folder::move_into(&self.code, self.text("trash")?.as_ref())?;
            let _ = folder::delete(&old);
        }
        Ok(())
    }

    fn fetch(&self) -> Res<()> {
        let Some(commit) = self.job["source"]["commit"].as_str() else {
            self.empty()?;
            return Ok(std::fs::create_dir_all(&self.code)?);
        };
        if let Err(e) = code::check_out(&self.settings, &self.code, commit) {
            eprintln!("caribou: starting this copy afresh: {e}");
            let _ = std::fs::remove_file(self.copy.join("ready"));
            self.empty()?;
            code::check_out(&self.settings, &self.code, commit)?;
        }
        Ok(())
    }

    fn progress(&self) -> Option<Progress> {
        let named = self.job["source"]["resume"].as_array()?.iter();
        let paths: Vec<String> = named.filter_map(|p| Some(p.as_str()?.into())).collect();
        (!paths.is_empty()).then(|| Progress {
            settings: self.settings.clone(),
            code: self.code.clone(),
            paths,
            packed: self.copy.join("progress.tar"),
            from: json!({"worker": self.job["machine"], "job": self.job["job"],
                "attempt": self.job["attempt"]}),
        })
    }

    fn command(&self, words: &[&str], folder: &Path) -> Res<ExitStatus> {
        let (program, args) = words.split_first().ok_or("no command given")?;
        let status = Command::new(program)
            .args(args)
            .current_dir(folder)
            .env("T3CODE_PROJECT_ROOT", self.text("project")?)
            .env("T3CODE_WORKTREE_PATH", &self.code)
            .stdin(Stdio::null())
            .status();
        status.or_else(|e| {
            eprintln!("caribou: {program}: {e}");
            let missing = e.kind() == std::io::ErrorKind::NotFound;
            Ok(ExitStatus::from_raw(
                (if missing { NOT_FOUND } else { NOT_RUNNABLE }) << 8,
            ))
        })
    }

    fn set_up(&self) -> Res<Option<ExitStatus>> {
        let ready = self.copy.join("ready");
        if self.job["source"].is_null() || ready.exists() {
            return Ok(None);
        }
        let script = match code::setup_script(&self.code) {
            Ok(script) => script,
            Err(e) => {
                eprintln!("caribou: {e}");
                return Ok(Some(ExitStatus::from_raw(NOT_THE_COMMAND << 8)));
            }
        };
        if let Some(script) = script {
            let status = self.command(&["sh", "-c", &script], &self.code)?;
            if !status.success() {
                eprintln!(
                    "caribou: the setup script in t3.json failed ({status}), so the command did not run"
                );
                return Ok(Some(ExitStatus::from_raw(NOT_THE_COMMAND << 8)));
            }
        }
        std::fs::write(ready, "")?;
        Ok(None)
    }

    fn save_results(&self, begun: SystemTime) -> Res<Option<String>> {
        let named = self.job["source"]["out"].as_array().into_iter().flatten();
        let mut paths: Vec<&str> = named.filter_map(Value::as_str).collect();
        paths.retain(|path| {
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
            let (bytes, changed) = measure(&full);
            total += bytes;
            if changed + SAMPLE < begun {
                eprintln!("caribou: --out {path}: the command left it as an earlier job made it");
            }
        }
        let why = if total / MB < self.settings.largest_result_mb {
            match code::send_results(&self.settings, &self.code, &paths) {
                Ok(commit) => return Ok(Some(commit)),
                Err(e) => format!("the results could not be sent ({e})"),
            }
        } else {
            format!("{} MB is too large to send", total / MB)
        };
        let kept = Path::new(self.text("kept")?);
        for path in &paths {
            let to = kept.join(path);
            std::fs::create_dir_all(to.parent().ok_or("bad path")?)?;
            std::fs::rename(self.code.join(path), to)?;
        }
        let machine = self.text("machine")?;
        eprintln!(
            "caribou: {why}, so it stays on {machine} in {}",
            kept.display()
        );
        Ok(None)
    }

    fn blame_machine(&self) -> Res<Option<Value>> {
        let gpu = self.job["booked"]["vram_mb"].as_u64() > Some(0);
        let free = disk_free_mb(&self.copy).unwrap_or(u64::MAX);
        let why = if free < self.settings.disk_reserve_mb {
            "its machine's disk is nearly full"
        } else if gpu && !gpu_answers() {
            "its machine's GPU does not answer"
        } else {
            return Ok(None);
        };
        eprintln!("caribou: {why}, so this attempt does not count");
        Ok(Some(json!({"why": why})))
    }

    fn run(&self) -> Res<Value> {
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
        if let Some(status) = self.set_up()? {
            let killed = scope.number("memory.events", "oom_kill") > 0;
            if !killed && let Some(blame) = self.blame_machine()? {
                return Ok(blame);
            }
            return Ok(json!({"exit": status.code(), "out_of_memory": self.note_memory(killed)}));
        }
        let folder = self
            .code
            .join(self.job["source"]["folder"].as_str().unwrap_or(""));
        let words: Vec<&str> = self.job["command"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .collect();

        std::fs::create_dir_all(&folder)?;
        let resumed = progress.as_ref().map_or(Ok(false), Progress::restore)?;
        if resumed {
            eprintln!("caribou: continuing from the progress saved by an earlier attempt");
        }
        if let Some(progress) = progress {
            std::thread::spawn(move || progress.keep_saving());
        }
        let started = SystemTime::now();
        let (begun, cpu) = (Instant::now(), scope.number("cpu.stat", "usage_usec"));
        let (busy, total) = machine_time();
        let status = self.command(&words, &folder)?;
        let (busy_after, total_after) = machine_time();
        let run_ms = begun.elapsed().as_millis() as u64;
        let cpu_ms = (scope.number("cpu.stat", "usage_usec") - cpu) / 1000;
        let killed = !status.success() && scope.number("memory.events", "oom_kill") > 0;

        if !status.success()
            && !killed
            && let Some(blame) = self.blame_machine()?
        {
            return Ok(blame);
        }
        let result = self.save_results(started).unwrap_or_else(|e| {
            eprintln!("caribou: the results are lost: {e}");
            None
        });
        Ok(
            json!({"exit": status.code(), "out_of_memory": self.note_memory(killed),
            "result": result, "run_ms": (!resumed).then_some(run_ms), "cpu_ms": cpu_ms,
            "peak_mb": peak.load(Ordering::Relaxed).div_ceil(MB),
            "busy_percent": (busy_after - busy) * 100 / (total_after - total).max(1)}),
        )
    }

    fn note_memory(&self, killed: bool) -> bool {
        if killed {
            let booked = &self.job["booked"]["ram_mb"];
            eprintln!("caribou: stopped for using more memory than it booked ({booked} MB)");
        }
        killed
    }
}

/// What it leaves in `report` is how the worker learns it finished.
pub fn run(settings: &Settings, order: &Path, report: &Path) -> Res<()> {
    let job: Value = serde_json::from_str(&std::fs::read_to_string(order)?)?;
    let copy = PathBuf::from(job["copy"].as_str().ok_or("the job has no copy")?);
    let runner = Runner {
        settings: settings.clone(),
        code: copy.join("code"),
        copy,
        job,
    };
    let done = runner
        .run()
        .inspect_err(|_| eprintln!("caribou: this attempt could not finish"))?;
    let partial = report.with_extension("partial");
    std::fs::write(&partial, done.to_string())?;
    Ok(std::fs::rename(partial, report)?)
}
