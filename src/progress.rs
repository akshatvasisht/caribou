use crate::folder::{check_no_link_above, delete};
use crate::machine::{disk_free_mb, measure};
use crate::protocol::{Attempt, Done, Load, Loaded, Request, Save, Saved};
use crate::wire::{self, Answer, MB, Res, STALLED, Settings};
use serde::de::DeserializeOwned;
use std::fs::File;
use std::io::{BufReader, Error, ErrorKind, Read, Write};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, SystemTime};

const CHANGING: &str = "it never stops changing. Name only what the command continues from";
/// A save that is being written settles sooner than this.
const TRIES_BEFORE_WORD: u32 = 10;

fn check_room(folder: &Path, reserve_mb: u64, bytes: u64) -> Res<()> {
    if disk_free_mb(folder)? < reserve_mb + (bytes / MB) {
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

pub struct Progress {
    pub settings: Settings,
    pub code: PathBuf,
    pub paths: Vec<String>,
    pub packed: PathBuf,
    pub worker: String,
    pub attempt: Attempt,
}

impl Progress {
    /// An earlier job may have left its own progress in this copy of the project.
    pub fn clear(&self) -> Res<()> {
        self.paths.iter().try_for_each(|path| {
            check_no_link_above(&self.code, path.as_ref())?;
            delete(&self.code.join(path))
        })
    }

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
        delete(&self.packed)?;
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

    fn open<T: DeserializeOwned>(&self, request: &Request) -> Res<(BufReader<TcpStream>, T)> {
        let stream = wire::connect(&self.settings)?;
        wire::write_request(&stream, request)?;
        let mut input = BufReader::new(stream);
        let reply = wire::read_reply(&mut input)?;
        input.get_ref().set_read_timeout(Some(STALLED))?;
        input.get_ref().set_write_timeout(Some(STALLED))?;
        Ok((input, reply))
    }

    fn receive(&self) -> Res<bool> {
        let job = self.attempt.0;
        let (input, Loaded { bytes: Some(bytes) }) = self.open(&Request::Load(Load { job }))?
        else {
            return Ok(false);
        };
        check_room(&self.code, self.settings.disk_reserve_mb, bytes * 2)?;
        copy_all(input, File::create(&self.packed)?, bytes)?;
        Ok(true)
    }

    fn send(&self) -> Res<()> {
        let bytes = self.packed.metadata()?.len();
        let (job, attempt) = self.attempt;
        let save = Request::Save(Save {
            worker: self.worker.clone(),
            job,
            attempt,
            bytes,
            received: PathBuf::new(),
        });
        let (mut input, Done {}) = self.open(&save)?;
        copy_all(File::open(&self.packed)?, input.get_ref(), bytes)?;
        match wire::read_reply::<Saved>(&mut input)?.saved {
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

    fn save(&self, last: &mut (u64, SystemTime)) -> Res<bool> {
        let now = self.state();
        let fresh = |t: SystemTime| t.elapsed().is_ok_and(|age| age < self.settings.pause());
        let there = |p: &&String| self.code.join(p).symlink_metadata().is_ok();
        let paths: Vec<_> = self.paths.iter().filter(there).collect();
        if now == *last || paths.is_empty() {
            return Ok(false);
        }
        if fresh(now.1) {
            return Err(CHANGING.into());
        }
        check_room(&self.code, self.settings.disk_reserve_mb, now.0)?;
        let packed = self.tar(&["--create"], &paths);
        if self.state() != now {
            return Err(CHANGING.into());
        }
        packed?;
        self.send()?;
        *last = now;
        Ok(true)
    }

    pub fn keep_saving(&self) -> Res<()> {
        let percent = self.settings.most_time_saving_percent.get();
        let mut last = self.state();
        let (mut saved, mut failed) = (false, 0);
        loop {
            let begun = Instant::now();
            match self.save(&mut last) {
                Ok(new) => {
                    failed = 0;
                    if new {
                        wire::say_once(&mut saved, "progress saved");
                    }
                }
                Err(e) => {
                    failed += 1;
                    if failed == TRIES_BEFORE_WORD {
                        eprintln!("caribou: progress not saved: {e}");
                    }
                }
            }
            let _ = delete(&self.packed);
            let rest = begun.elapsed() * (100 - percent) / percent;
            std::thread::sleep(rest.max(self.settings.pause()));
        }
    }
}

#[derive(Clone)]
pub struct Shelf {
    pub folder: PathBuf,
    pub reserve_mb: u64,
}

impl Shelf {
    fn file(&self, job: i64) -> PathBuf {
        self.folder.join(format!("{job}.progress"))
    }

    pub fn receive(&self, save: &mut Save, input: &mut BufReader<TcpStream>) -> Res<()> {
        let (job, bytes) = (save.job, save.bytes);
        if let Err(e) = check_room(&self.folder, self.reserve_mb, bytes) {
            let why = format!("on the coordinator: {e}");
            Answer::refusal(&why).send(input.get_ref())?;
            return Err(e);
        }
        wire::write_reply(input.get_ref(), &Done {})?;
        input.get_ref().set_read_timeout(Some(STALLED))?;
        let now = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH)?;
        let part = self.folder.join(format!("{job}.{}.part", now.as_nanos()));
        let mut file = File::create(&part)?;
        let done =
            copy_all(input, &file, bytes).and_then(|_| Ok(file.flush().and(file.sync_all())?));
        done.inspect_err(|_| {
            let _ = std::fs::remove_file(&part);
        })?;
        save.received = part;
        Ok(())
    }

    pub fn send(&self, load: &Load, stream: &TcpStream) -> Res<()> {
        let Ok(file) = File::open(self.file(load.job)) else {
            return wire::write_reply(stream, &Loaded { bytes: None });
        };
        stream.set_write_timeout(Some(STALLED))?;
        let bytes = file.metadata()?.len();
        wire::write_reply(stream, &Loaded { bytes: Some(bytes) })?;
        copy_all(file, stream, bytes)
    }

    pub fn keep(&self, save: &Save) -> Res<()> {
        Ok(std::fs::rename(&save.received, self.file(save.job))?)
    }

    pub fn forget(&self, job: i64) {
        let _ = std::fs::remove_file(self.file(job));
    }

    pub fn tidy(&self, open: &[i64]) -> Res<()> {
        let wanted: Vec<PathBuf> = open.iter().map(|job| self.file(*job)).collect();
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
