use crate::machine::{disk_free_mb, measure};
use crate::wire::{self, Res, Settings};
use serde_json::{Value, json};
use std::fs::File;
use std::io::{BufReader, Error, ErrorKind, Read, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant, SystemTime};

const STALLED: Duration = Duration::from_secs(600);

fn check_room(folder: &Path, reserve_mb: u64, bytes: u64) -> Res<()> {
    if disk_free_mb(folder)? < reserve_mb + (bytes >> 20) {
        return Err("the disk is nearly full".into());
    }
    Ok(())
}

/// Copies exactly this many bytes, or fails: a connection that was cut can look like one that ended.
fn copy_all(from: impl Read, mut to: impl Write, bytes: u64) -> Res<()> {
    if std::io::copy(&mut from.take(bytes), &mut to)? < bytes {
        return Err(Error::new(ErrorKind::UnexpectedEof, "cut off").into());
    }
    Ok(())
}

fn remove(path: &Path) -> Res<()> {
    let gone = match path.symlink_metadata() {
        Ok(found) if found.is_dir() => std::fs::remove_dir_all(path),
        _ => std::fs::remove_file(path),
    };
    match gone {
        Err(e) if e.kind() != ErrorKind::NotFound => Err(e.into()),
        _ => Ok(()),
    }
}

/// What one attempt saves so that the next can continue from it.
pub struct Progress {
    pub settings: Settings,
    pub code: PathBuf,
    pub paths: Vec<String>,
    /// The packed files, while they are being sent or received.
    pub packed: PathBuf,
    /// The worker, job and attempt this is from.
    pub from: Value,
}

impl Progress {
    /// An earlier job may have left its own progress in this copy of the project.
    pub fn clear(&self) -> Res<()> {
        self.paths
            .iter()
            .try_for_each(|p| remove(&self.code.join(p)))
    }

    /// Puts back what the last attempt saved. False when it saved nothing.
    pub fn restore(&self) -> Res<bool> {
        let mut told = false;
        let found = loop {
            match self.receive() {
                Err(e) if e.is::<Error>() => {
                    wire::say_once(&mut told, &format!("waiting for saved progress: {e}"));
                    std::thread::sleep(self.settings.pause());
                }
                done => break done?,
            }
        };
        if found {
            self.clear()?;
            self.tar(&["--extract"], &[])?;
        }
        remove(&self.packed)?;
        Ok(found)
    }

    fn tar(&self, how: &[&str], paths: &[&String]) -> Res<()> {
        let mut command = Command::new("tar");
        command.args(how).arg("--file").arg(&self.packed);
        command.arg("--directory").arg(&self.code).arg("--");
        let out = command.args(paths).output()?;
        if !out.status.success() {
            return Err(String::from_utf8_lossy(&out.stderr).trim().into());
        }
        Ok(())
    }

    /// Asks for a transfer, and returns the connection to use for it with the answer.
    fn ask(&self, kind: &str, bytes: u64) -> Res<(BufReader<TcpStream>, Value)> {
        let stream = wire::connect(&self.settings)?;
        let mut request = self.from.clone();
        request["do"] = kind.into();
        request["bytes"] = bytes.into();
        wire::write_message(&stream, &request)?;
        let mut input = BufReader::new(stream);
        let reply = wire::read_reply(&mut input)?;
        input.get_ref().set_read_timeout(Some(STALLED))?;
        input.get_ref().set_write_timeout(Some(STALLED))?;
        Ok((input, reply))
    }

    fn reserve_mb(&self) -> Res<u64> {
        self.settings.num("disk_reserve_mb")
    }

    fn receive(&self) -> Res<bool> {
        let (input, reply) = self.ask("load", 0)?;
        let Some(bytes) = reply["bytes"].as_u64() else {
            return Ok(false);
        };
        check_room(&self.code, self.reserve_mb()?, bytes * 2)?;
        copy_all(input, File::create(&self.packed)?, bytes)?;
        Ok(true)
    }

    fn send(&self) -> Res<()> {
        let bytes = self.packed.metadata()?.len();
        let (mut input, _) = self.ask("save", bytes)?;
        copy_all(File::open(&self.packed)?, input.get_ref(), bytes)?;
        match wire::read_reply(&mut input)?["saved"] == true {
            true => Ok(()),
            false => Err("this attempt was given up".into()),
        }
    }

    fn state(&self) -> (u64, SystemTime) {
        let all = self.paths.iter().map(|p| measure(&self.code.join(p)));
        all.fold((0, SystemTime::UNIX_EPOCH), |a, b| {
            (a.0 + b.0, a.1.max(b.1))
        })
    }

    /// Sends what is there if it is new. False when it is not, or when it is still being written.
    fn save(&self, last: &mut (u64, SystemTime)) -> Res<bool> {
        let now = self.state();
        let fresh = |t: SystemTime| t.elapsed().is_ok_and(|age| age < self.settings.pause());
        let there = |p: &&String| self.code.join(p).symlink_metadata().is_ok();
        let paths: Vec<_> = self.paths.iter().filter(there).collect();
        if now == *last || fresh(now.1) || paths.is_empty() {
            return Ok(false);
        }
        check_room(&self.code, self.reserve_mb()?, now.0)?;
        let packed = self.tar(&["--create"], &paths);
        if self.state() != now {
            return Ok(false);
        }
        packed?;
        self.send()?;
        *last = now;
        Ok(true)
    }

    /// Saves again and again while the command runs, for a limited part of the time.
    pub fn keep_saving(&self) -> Res<()> {
        let percent = self.settings.num("saving_percent")?.clamp(1, 100) as u32;
        let mut last = self.state();
        let (mut saved, mut failed) = (false, false);
        loop {
            let begun = Instant::now();
            match self.save(&mut last) {
                Ok(true) => wire::say_once(&mut saved, "progress saved"),
                Ok(false) => {}
                Err(e) => wire::say_once(&mut failed, &format!("progress not saved yet: {e}")),
            }
            let _ = remove(&self.packed);
            let rest = begun.elapsed() * (100 - percent) / percent;
            std::thread::sleep(rest.max(self.settings.pause()));
        }
    }
}

/// Where the coordinator keeps the last progress of each open job.
#[derive(Clone)]
pub struct Shelf {
    pub folder: PathBuf,
    pub reserve_mb: u64,
}

impl Shelf {
    fn file(&self, job: &Value) -> PathBuf {
        self.folder.join(format!("{job}.progress"))
    }

    /// Receives a whole file next to where it belongs. Only `keep` makes it count.
    pub fn receive(&self, request: &Value, input: &mut BufReader<TcpStream>) -> Res<PathBuf> {
        let job = request["job"].as_u64().ok_or("job missing")?;
        let bytes = request["bytes"].as_u64().ok_or("bytes missing")?;
        if let Err(e) = check_room(&self.folder, self.reserve_mb, bytes) {
            let why = format!("on the coordinator: {e}");
            wire::write_message(input.get_ref(), &json!({"error": why}))?;
            return Err(e);
        }
        wire::write_message(input.get_ref(), &json!({}))?;
        input.get_ref().set_read_timeout(Some(STALLED))?;
        let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH)?;
        let part = self.folder.join(format!("{job}.{}.part", now.as_nanos()));
        let mut file = File::create(&part)?;
        let done =
            copy_all(input, &file, bytes).and_then(|_| Ok(file.flush().and(file.sync_all())?));
        done.inspect_err(|_| {
            let _ = std::fs::remove_file(&part);
        })?;
        Ok(part)
    }

    pub fn send(&self, request: &Value, stream: &TcpStream) -> Res<()> {
        let Ok(file) = File::open(self.file(&request["job"])) else {
            return wire::write_message(stream, &json!({}));
        };
        stream.set_write_timeout(Some(STALLED))?;
        let bytes = file.metadata()?.len();
        wire::write_message(stream, &json!({"bytes": bytes}))?;
        copy_all(file, stream, bytes)
    }

    pub fn keep(&self, job: &Value, part: &Path) -> Res<()> {
        Ok(std::fs::rename(part, self.file(job))?)
    }

    pub fn forget(&self, job: &Value) {
        let _ = std::fs::remove_file(self.file(job));
    }

    /// Deletes what a coordinator that was stopped left behind.
    pub fn tidy(&self, open: &[&Value]) -> Res<()> {
        let wanted: Vec<PathBuf> = open.iter().map(|job| self.file(job)).collect();
        for entry in std::fs::read_dir(&self.folder)? {
            let path = entry?.path();
            let ours = path
                .extension()
                .is_some_and(|e| e == "part" || e == "progress");
            if ours && !wanted.contains(&path) {
                std::fs::remove_file(path)?;
            }
        }
        Ok(())
    }
}
