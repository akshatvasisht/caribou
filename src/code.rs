use crate::wire::{self, Refused, Res, Settings};
use serde_json::{Value, json};
use std::io::{BufReader, Read, Write};
use std::net::{Shutdown, TcpStream};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

/// Enough that a link losing half of everything does not cost a finished job its results.
const TRIES: usize = 12;
const STALLED: Duration = Duration::from_secs(600);

pub struct Git<'a> {
    pub folder: &'a Path,
    pub index: Option<&'a Path>,
}

impl Git<'_> {
    fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new("git");
        command.arg("-C").arg(self.folder).args(args);
        for who in ["AUTHOR", "COMMITTER"] {
            command.env(format!("GIT_{who}_NAME"), "pool");
            command.env(format!("GIT_{who}_EMAIL"), "pool");
        }
        if let Some(index) = self.index {
            command.env("GIT_INDEX_FILE", index);
        }
        command
    }
    pub fn run(&self, args: &[&str]) -> Res<String> {
        let out = self.command(args).stdin(Stdio::null()).output()?;
        if !out.status.success() {
            let said = String::from_utf8_lossy(&out.stderr);
            return Err(format!("git {}: {}", args[0], said.trim()).into());
        }
        Ok(String::from_utf8(out.stdout)?.trim_end().into())
    }
    /// Runs a transfer with the store, waiting for as long as the coordinator does not answer.
    fn transfer(&self, settings: &Settings, args: &[&str]) -> Res<()> {
        let mut told = false;
        let mut tries = 0;
        loop {
            let out = self
                .command(&["-c", "protocol.ext.allow=always"])
                .args(args)
                .env("POOL_SETTINGS", settings.file())
                .stdin(Stdio::null())
                .output()?;
            if out.status.success() {
                return Ok(());
            }
            match wire::call(settings, &json!({"do": "status", "job": 0})) {
                Ok(reply) if reply["full"] == true => {
                    if !told {
                        eprintln!("pool: waiting: the coordinator's disk is nearly full");
                        told = true;
                    }
                }
                Ok(_) => tries += 1,
                Err(e) if e.is::<Refused>() => return Err(e),
                Err(e) if !told => {
                    eprintln!("pool: waiting for an answer: {e}");
                    told = true;
                }
                Err(_) => {}
            }
            if tries == TRIES {
                let said = String::from_utf8_lossy(&out.stderr);
                return Err(format!("git {}: {}", args[0], said.trim()).into());
            }
            std::thread::sleep(settings.pause());
        }
    }
    fn send(&self, settings: &Settings, commit: &str, kind: &str) -> Res<()> {
        let refspec = format!("{commit}:refs/{kind}/{commit}");
        let store = store();
        let args = ["push", "--quiet", "--no-verify", &store, &refspec];
        self.transfer(settings, &args)
    }
    fn fetch(&self, settings: &Settings, commit: &str, kind: &str) -> Res<()> {
        let (store, name) = (store(), format!("refs/{kind}/{commit}"));
        let args = [
            "fetch",
            "--quiet",
            "--no-tags",
            "--no-write-fetch-head",
            &store,
            &name,
        ];
        self.transfer(settings, &args)
    }
}

fn store() -> String {
    format!("ext::/proc/{}/exe git %s", std::process::id())
}

fn at(folder: &Path) -> Git<'_> {
    Git {
        folder,
        index: None,
    }
}

/// The main Git folder, which every worktree of a project shares.
pub fn project(folder: &Path) -> String {
    let args = ["rev-parse", "--path-format=absolute", "--git-common-dir"];
    let found = at(folder).run(&args);
    let found = found.unwrap_or(folder.display().to_string());
    found.trim_end_matches("/.git").into()
}

fn inside(folder: &str, path: &str) -> Res<String> {
    let mut parts = Vec::new();
    let whole = Path::new(folder).join(path);
    for part in whole.components() {
        match part {
            Component::Normal(name) => parts.push(name.to_str().ok_or("--out: not valid text")?),
            Component::CurDir => {}
            Component::ParentDir if parts.pop().is_some() => {}
            _ => return Err(format!("--out {path}: it must be inside the project").into()),
        }
    }
    if parts.is_empty() {
        return Err(format!("--out {path}: name something inside the project").into());
    }
    Ok(parts.join("/"))
}

/// Sends the project as it is now, with uncommitted changes. Null when it is not in Git.
pub fn snapshot(settings: &Settings, folder: &Path, out: &[String]) -> Res<Value> {
    let Ok(top) = at(folder).run(&["rev-parse", "--show-toplevel"]) else {
        if out.is_empty() {
            return Ok(Value::Null);
        }
        return Err("--out needs a project that is in Git".into());
    };
    let prefix = at(folder).run(&["rev-parse", "--show-prefix"])?;
    let out: Vec<String> = out.iter().map(|p| inside(&prefix, p)).collect::<Res<_>>()?;
    let top_path = Path::new(&top);
    let args = ["rev-parse", "--path-format=absolute", "--git-path", "index"];
    let index = PathBuf::from(at(top_path).run(&args)?);
    let copy = index.with_file_name(format!("pool-index-{}", std::process::id()));
    if index.exists() {
        std::fs::copy(&index, &copy)?;
    }
    let git = Git {
        folder: top_path,
        index: Some(&copy),
    };
    let tree = git
        .run(&["add", "--all"])
        .and_then(|_| git.run(&["write-tree"]));
    let _ = std::fs::remove_file(&copy);
    let tree = tree?;
    let mut args = vec!["commit-tree", &tree, "-m", "pool"];
    let head = git.run(&["rev-parse", "--quiet", "--verify", "HEAD"]);
    if let Ok(head) = &head {
        args.extend(["-p", head]);
    }
    let commit = git.run(&args)?;
    git.send(settings, &commit, "code")?;
    Ok(json!({"commit": commit, "tree": tree, "top": top, "folder": prefix, "out": out}))
}

/// Makes `folder` match a snapshot. Ignored files stay: they are the packages and build caches.
pub fn check_out(settings: &Settings, folder: &Path, commit: &str) -> Res<()> {
    std::fs::create_dir_all(folder)?;
    let git = at(folder);
    git.run(&["init", "--quiet"])?;
    git.fetch(settings, commit, "code")?;
    git.run(&["checkout", "--quiet", "--force", "--detach", commit])?;
    git.run(&["clean", "-ffd", "--quiet"])?;
    Ok(())
}

/// Reads no attributes, so that results arrive exactly as they were made.
fn exact(git: &Git, args: &[&str]) -> Res<String> {
    let empty = git.run(&["hash-object", "-w", "-t", "tree", "/dev/null"])?;
    let source = format!("--attr-source={empty}");
    git.run(&[&[&source, "-c", "core.autocrlf=false"], args].concat())
}

pub fn send_results(settings: &Settings, folder: &Path, paths: &[&str]) -> Res<String> {
    let index = folder.join(".git/pool-index");
    let _ = std::fs::remove_file(&index);
    let git = Git {
        folder,
        index: Some(&index),
    };
    exact(&git, &[&["add", "--force", "--"], paths].concat())?;
    let tree = git.run(&["write-tree"])?;
    let commit = git.run(&["commit-tree", &tree, "-m", "pool"])?;
    git.send(settings, &commit, "results")?;
    Ok(commit)
}

pub fn bring_back(settings: &Settings, top: &Path, commit: &str) -> Res<()> {
    let args = [
        "rev-parse",
        "--path-format=absolute",
        "--git-path",
        "pool-results",
    ];
    let index = PathBuf::from(format!("{}-{}", at(top).run(&args)?, std::process::id()));
    let git = Git {
        folder: top,
        index: Some(&index),
    };
    git.fetch(settings, commit, "results")?;
    let done = git
        .run(&["read-tree", commit])
        .and_then(|_| exact(&git, &["checkout-index", "--all", "--force"]));
    let _ = std::fs::remove_file(&index);
    done.map(|_| ())
}

pub fn open_store(store: &Path) -> Res<()> {
    std::fs::create_dir_all(store)?;
    at(store).run(&["init", "--quiet", "--bare"])?;
    Ok(())
}

/// Every snapshot and result in the store: its name, its commit and when it was made.
pub fn stored(store: &Path) -> Res<Vec<(String, String, u64)>> {
    let format = "--format=%(refname) %(objectname) %(committerdate:unix)";
    let list = at(store).run(&["for-each-ref", format])?;
    let read = |line: &str| {
        let mut words = line.split(' ');
        let (name, commit) = (words.next()?, words.next()?);
        Some((name.into(), commit.into(), words.next()?.parse().ok()?))
    };
    Ok(list.lines().filter_map(read).collect())
}

pub fn forget(store: &Path, name: &str) -> Res<()> {
    at(store).run(&["update-ref", "-d", name]).map(|_| ())
}

fn pump(mut from: impl Read, mut to: impl Write) {
    let mut bytes = [0; 1 << 16];
    while let Ok(count) = from.read(&mut bytes)
        && count > 0
        && to.write_all(&bytes[..count]).is_ok()
        && to.flush().is_ok()
    {}
}

/// Git runs this to reach the store: it passes bytes between Git and the coordinator.
pub fn connect(settings: &Settings, service: &str) -> Res<()> {
    let stream = wire::connect(settings)?;
    stream.set_read_timeout(Some(STALLED))?;
    stream.set_write_timeout(Some(STALLED))?;
    wire::write_message(&stream, &json!({"do": "git", "service": service}))?;
    let sending = stream.try_clone()?;
    std::thread::spawn(move || {
        pump(std::io::stdin(), &sending);
        let _ = sending.shutdown(Shutdown::Write);
    });
    pump(&stream, std::io::stdout());
    Ok(())
}

/// The other end of `connect`.
pub fn serve(store: &Path, service: &str, input: BufReader<TcpStream>) -> Res<()> {
    if !["upload-pack", "receive-pack"].contains(&service) {
        return Err("unknown Git service".into());
    }
    let stream = input.get_ref().try_clone()?;
    stream.set_read_timeout(Some(STALLED))?;
    stream.set_write_timeout(Some(STALLED))?;
    let mut child = Command::new("git")
        .arg(service)
        .arg(store)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let to_git = child.stdin.take().ok_or("git stdin")?;
    let from_git = child.stdout.take().ok_or("git stdout")?;
    std::thread::spawn(move || pump(input, to_git));
    pump(from_git, &stream);
    let _ = stream.shutdown(Shutdown::Both);
    child.wait()?;
    Ok(())
}

/// The command T3 Code runs for a new worktree.
pub fn setup_script(folder: &Path) -> Res<Option<String>> {
    let Ok(text) = std::fs::read_to_string(folder.join("t3.json")) else {
        return Ok(None);
    };
    let config: Value = serde_json::from_str(&text).map_err(|e| format!("t3.json: {e}"))?;
    let scripts = config["scripts"].as_array().into_iter().flatten();
    let mut setup = scripts.filter(|s| s["runOnWorktreeCreate"] == true);
    Ok(setup
        .next()
        .and_then(|s| s["command"].as_str())
        .map(String::from))
}
