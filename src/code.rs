use crate::folder;
use crate::machine::measure;
use crate::protocol::{self, PART, Request, Source, Status};
use crate::wire::{self, MB, Refused, Res, SETTINGS_VARIABLE, STALLED, Settings};
use serde::Deserialize;
use std::collections::{HashMap, HashSet};
use std::ffi::OsStr;
use std::fs::{File, Metadata};
use std::io::{BufReader, Read, Write};
use std::net::{Shutdown, TcpStream};
use std::os::unix::ffi::OsStrExt;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

/// Enough that a link losing half of everything does not cost a finished job its results.
const TRIES: usize = 12;

/// Asks for the machines alone. No job has the number 0.
pub const NO_JOBS: Status = Status {
    job: Some(0),
    project: None,
};

const SUBMODULE: &str = "160000 ";

/// Git offers this many commits in its first message, which is often the last.
const OFFERED: i32 = 16;

/// Python takes a compiled file for current while its source has the same size and was written in the same second.
/// The time given to a file is that of the system's last tick, up to 10 ms ago.
const SAME_TIME: Duration = Duration::from_millis(1010);

/// T3 Code decides what `t3.json` looks like.
#[derive(Deserialize)]
struct Project {
    #[serde(default)]
    scripts: Vec<Script>,
}

#[derive(Deserialize)]
struct Script {
    command: String,
    #[serde(default, rename = "runOnWorktreeCreate")]
    for_a_new_copy: bool,
}

struct Git<'a> {
    folder: &'a Path,
    index: Option<&'a Path>,
    /// Takes what arrives in place of the project, whose Git would keep it.
    apart: Option<&'a Path>,
    borrowed: &'a str,
    options: Vec<String>,
}

impl Git<'_> {
    /// In a hook, Git's own variables name the folder and index of the commit being made.
    fn command(&self, args: &[&str]) -> Command {
        let mut command = Command::new("git");
        command.arg("-C").arg(self.folder);
        command.args(&self.options).args(args);
        for named in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"] {
            command.env_remove(named);
        }
        for who in ["AUTHOR", "COMMITTER"] {
            command.env(format!("GIT_{who}_NAME"), "caribou");
            command.env(format!("GIT_{who}_EMAIL"), "caribou");
        }
        if let Some(index) = self.index {
            command.env("GIT_INDEX_FILE", index);
        }
        if let Some(apart) = self.apart {
            command.env("GIT_OBJECT_DIRECTORY", apart);
        }
        if !self.borrowed.is_empty() {
            command.env("GIT_ALTERNATE_OBJECT_DIRECTORIES", self.borrowed);
        }
        command
    }
    fn run(&self, args: &[&str]) -> Res<String> {
        Ok(String::from_utf8(self.bytes(args)?)?.trim_end().into())
    }
    /// The name of a file need not be valid text.
    fn bytes(&self, args: &[&str]) -> Res<Vec<u8>> {
        let out = self.command(args).stdin(Stdio::null()).output();
        let out = out.map_err(|e| format!("git could not start: {e}"))?;
        if !out.status.success() {
            let said = String::from_utf8_lossy(&out.stderr);
            return Err(format!("git {}: {}", args[0], said.trim()).into());
        }
        Ok(out.stdout)
    }
    /// The files here that Git lists.
    fn files(&self, which: &[&str]) -> Res<HashSet<PathBuf>> {
        let listed = self.bytes(&[&["ls-files", "-z"], which].concat())?;
        let paths = listed
            .split(|b| *b == 0)
            .map(|path| Path::new(OsStr::from_bytes(path)));
        let here = |path: &&Path| {
            let found = self.folder.join(path).symlink_metadata();
            found.is_ok_and(|found| !found.is_dir())
        };
        Ok(paths.filter(here).map(Path::to_path_buf).collect())
    }
    /// Runs a transfer with the store, waiting for as long as the coordinator does not answer. A try that fails is
    /// repeated without `first`.
    fn transfer(&self, settings: &Settings, first: &[&str], args: &[&str], kind: &str) -> Res<()> {
        let waiting = format!("still trying to {} the {kind}", args[0]);
        let mut told = false;
        let mut tries = 0;
        loop {
            let out = self
                .command(&["-c", "protocol.ext.allow=always"])
                .args(if tries == 0 { first } else { &[] })
                .args(args)
                .envs(settings.file.iter().map(|file| (SETTINGS_VARIABLE, file)))
                .stdin(Stdio::null())
                .output()?;
            if out.status.success() {
                return Ok(());
            }
            match wire::call(settings, &NO_JOBS) {
                Ok(reply) if reply.full => {
                    let why = "the coordinator's disk is nearly full";
                    wire::say_once(&mut told, &format!("{waiting}: {why}"));
                }
                Ok(_) => tries += 1,
                Err(e) if e.is::<Refused>() => return Err(e),
                Err(e) => wire::say_once(&mut told, &format!("{waiting}: {e}")),
            }
            if tries == TRIES {
                let said = String::from_utf8_lossy(&out.stderr);
                return Err(format!("git {}: {}", args[0], said.trim()).into());
            }
            std::thread::sleep(settings.pause());
        }
    }
    /// A push sends uncommitted files again although the store has them, unless Git takes the repository for shallow.
    fn send(&self, settings: &Settings, commit: &str, kind: &str) -> Res<()> {
        let refspec = format!("{commit}:refs/{kind}/{commit}");
        let store = store();
        let args = [
            "push",
            "--quiet",
            "--no-verify",
            "--recurse-submodules=no",
            &store,
            &refspec,
        ];
        self.transfer(settings, &["--shallow-file", "/dev/null"], &args, kind)
    }
    fn fetch(&self, settings: &Settings, commit: &str, kind: &str) -> Res<()> {
        let (store, name) = (store(), format!("refs/{kind}/{commit}"));
        let args = [
            "fetch",
            "--quiet",
            "--no-tags",
            "--recurse-submodules=no",
            "--no-write-fetch-head",
            &store,
            &name,
        ];
        self.transfer(settings, &[], &args, kind)
    }
}

fn store() -> String {
    format!("ext::/proc/{}/exe git %s", std::process::id())
}

fn at(folder: &Path) -> Git<'_> {
    Git {
        folder,
        index: None,
        apart: None,
        borrowed: "",
        options: Vec::new(),
    }
}

fn objects(folder: &Path) -> Res<String> {
    let args = [
        "rev-parse",
        "--path-format=absolute",
        "--git-path",
        "objects",
    ];
    let path = at(folder).run(&args)?;
    let quoted = path.replace('\\', r"\\").replace('"', "\\\"");
    Ok(format!("\"{quoted}\""))
}

/// The main Git folder, which every worktree of a project shares.
pub fn project(folder: &Path) -> String {
    let args = ["rev-parse", "--path-format=absolute", "--git-common-dir"];
    let found = at(folder).run(&args);
    let found = found.unwrap_or(folder.display().to_string());
    found.trim_end_matches("/.git").into()
}

/// Without `..`. Links stay, since they may lead elsewhere on another machine.
fn full(folder: &Path, path: &Path) -> PathBuf {
    let mut full = PathBuf::new();
    for part in folder.join(path).components() {
        if part == Component::ParentDir {
            full.pop();
        } else {
            full.push(part);
        }
    }
    full
}

fn text(path: &Path) -> Res<String> {
    Ok(path.to_str().ok_or("a path is not valid text")?.into())
}

fn inside(top: &Path, folder: &Path, path: &str, flag: &str) -> Res<String> {
    let full = full(folder, Path::new(path));
    let rest = full.strip_prefix(top).unwrap_or(Path::new(""));
    if rest == Path::new("") {
        return Err(format!("{flag} {path}: name something inside the project").into());
    }
    folder::check_no_link_above(top, rest).map_err(|e| format!("{flag} {e}"))?;
    text(rest)
}

/// What the command reads is sent if it is in the project. Otherwise its machine must have it. What a link leads
/// to is read as well.
fn sort_out(
    settings: &Settings,
    top: Option<&Path>,
    folder: &Path,
    reads: &[String],
) -> Res<(Vec<String>, Vec<String>)> {
    let (mut send, mut there, mut size) = (Vec::new(), Vec::new(), 0);
    let mut left: Vec<(PathBuf, PathBuf)> =
        reads.iter().map(|p| (folder.into(), p.into())).collect();
    while let Some((folder, path)) = left.pop() {
        let (full, name) = (full(&folder, &path), path.display());
        let Some(rest) = top.and_then(|top| full.strip_prefix(top).ok()) else {
            if path.is_relative() {
                return Err(format!("--in {name}: the command runs in a copy of the project, so what is outside the project needs its full path").into());
            }
            there.push(text(&full)?);
            continue;
        };
        full.symlink_metadata()
            .map_err(|e| format!("--in {name}: {e}"))?;
        let rest = text(rest)?;
        if send.contains(&rest) {
            continue;
        }
        send.push(rest);
        size += measure(&full).0;
        if let (Ok(target), Some(folder)) = (full.read_link(), full.parent()) {
            left.push((folder.into(), target));
        }
    }
    let (size, most) = (size / MB, settings.largest_transfer_mb);
    if size >= most {
        return Err(format!("--in: {size} MB is too much to send, the most is {most} MB. Put it outside the project, at the same full path on each machine that may run this, and name that path").into());
    }
    Ok((send, there))
}

/// A command that was killed leaves its files beside the project's index.
fn remove_abandoned(folder: &Path) -> Res<()> {
    for path in folder::entries(folder)? {
        let name = path.file_name().and_then(OsStr::to_str).unwrap_or("");
        let owner = name
            .strip_prefix("caribou-")
            .and_then(|n| n.rsplit_once('-'));
        let owner = owner.and_then(|(_, n)| n.split('.').next()?.parse::<u32>().ok());
        if owner.is_some_and(|id| !Path::new(&format!("/proc/{id}")).exists()) {
            folder::delete(&path)?;
        }
    }
    Ok(())
}

/// The copied index keeps its time, or Git would take a file changed just after the index was written
/// for unchanged.
fn whole(top: &Path, ignored: &[&str]) -> Res<(String, String)> {
    let args = ["rev-parse", "--path-format=absolute", "--git-path"];
    let place = |name| at(top).run(&[&args[..], &[name]].concat());
    let index = PathBuf::from(place("index")?);
    let copy = index.with_file_name(format!("caribou-index-{}", std::process::id()));
    remove_abandoned(index.parent().ok_or("no Git folder")?)?;
    if index.exists() {
        std::fs::copy(&index, &copy)?;
        File::open(&copy)?.set_modified(index.metadata()?.modified()?)?;
    }
    let list = copy.with_extension("large");
    let tree = write_tree(top, &copy, &list, ignored);
    let _ = std::fs::remove_file(&copy);
    let _ = std::fs::remove_file(&list);
    let (tree, mut objects) = tree?;
    objects.push(self::objects(top)?);
    Ok((tree, objects.join(":")))
}

/// Files travel as they are here, since the machine that runs the job may not have the filter or the server its
/// large files are kept on.
fn without_filters<'a>(git: &Git<'a>) -> Git<'a> {
    let every = r"^filter\..*\.(clean|smudge|process|required)$";
    let keys = git.run(&["config", "--name-only", "--get-regexp", every]);
    let keys = keys.unwrap_or_default();
    let off = keys
        .lines()
        .flat_map(|key| ["-c".into(), format!("{key}=")]);
    Git {
        options: off.collect(),
        ..*git
    }
}

fn write_tree(
    top: &Path,
    index: &Path,
    list: &Path,
    ignored: &[&str],
) -> Res<(String, Vec<String>)> {
    let git = without_filters(&Git {
        index: Some(index),
        ..at(top)
    });
    git.run(&["add", "--all"])?;
    let filtered = if git.options.is_empty() {
        HashSet::new()
    } else {
        git.files(&["--", ":(exclude,attr:!filter)"])?
    };
    if !filtered.is_empty() {
        let filtered: Vec<&[u8]> = filtered.iter().map(|p| p.as_os_str().as_bytes()).collect();
        std::fs::write(list, filtered.join(&0))?;
        let from = format!("--pathspec-from-file={}", list.display());
        let args = ["--literal-pathspecs", "add", "--renormalize"];
        git.run(&[&args[..], &[&from, "--pathspec-file-nul"]].concat())?;
    }
    let mut objects = Vec::new();
    fill_submodules(&git, &mut objects)?;
    if !ignored.is_empty() {
        let args = ["--literal-pathspecs", "add", "--force", "--"];
        git.run(&[&args[..], ignored].concat())?;
        fill_submodules(&git, &mut objects)?;
    }
    let git = Git {
        borrowed: &objects.join(":"),
        ..git
    };
    Ok((git.run(&["write-tree"])?, objects))
}

/// A machine may not reach the server that a submodule comes from.
fn fill_submodules(git: &Git, objects: &mut Vec<String>) -> Res<()> {
    let listed = git.bytes(&["ls-files", "-z", "--stage"])?;
    for entry in String::from_utf8_lossy(&listed).split('\0') {
        let Some((_, path)) = entry
            .split_once('\t')
            .filter(|_| entry.starts_with(SUBMODULE))
        else {
            continue;
        };
        let folder = git.folder.join(path);
        if !folder.join(".git").exists() {
            continue;
        }
        let (tree, more) = whole(&folder, &[])?;
        objects.push(more);
        let git = Git {
            borrowed: &objects.join(":"),
            options: git.options.clone(),
            ..*git
        };
        git.run(&["update-index", "--force-remove", "--", path])?;
        git.run(&["read-tree", &format!("--prefix={path}/"), &tree])?;
    }
    Ok(())
}

/// The paths are not sent, so only a machine that has them can run this. Two commands started in the same second need
/// commits of their own, since the store takes one push of a commit at a time.
pub fn snapshot(
    settings: &Settings,
    folder: &Path,
    reads: &[String],
    out: &[String],
    resume: &[String],
) -> Res<(Option<Source>, Vec<String>)> {
    let top = match top(folder) {
        Ok(top) => top,
        Err(e) if folder.ancestors().any(|f| f.join(".git").exists()) => return Err(e),
        Err(_) if out.is_empty() && resume.is_empty() => {
            return Ok((None, sort_out(settings, None, folder, reads)?.1));
        }
        Err(_) => return Err("--out and --resume need a project that is in Git".into()),
    };
    check_git()?;
    let top_path = Path::new(&top);
    let named = |paths: &[String], flag| -> Res<Vec<String>> {
        paths
            .iter()
            .map(|p| inside(top_path, folder, p, flag))
            .collect()
    };
    let (out, resume) = (named(out, "--out")?, named(resume, "--resume")?);
    let (send, there) = sort_out(settings, Some(top_path), folder, reads)?;
    let send: Vec<&str> = send.iter().map(String::as_str).collect();
    let (tree, objects) = whole(top_path, &send)?;
    let git = Git {
        borrowed: &objects,
        ..at(top_path)
    };
    let message = format!("caribou {}", std::process::id());
    let mut args = vec!["commit-tree", &tree, "-m", &message];
    let head = git.run(&["rev-parse", "--quiet", "--verify", "HEAD"]);
    let shallow = git.run(&["rev-parse", "--is-shallow-repository"])? == "true";
    if let Ok(head) = &head
        && !shallow
    {
        args.extend(["-p", head]);
    }
    let commit = git.run(&args)?;
    git.send(settings, &commit, "code")?;
    let source = Source {
        commit,
        tree,
        folder: at(folder).run(&["rev-parse", "--show-prefix"])?,
        top,
        out,
        resume,
    };
    Ok((Some(source), there))
}

/// A Git command that was killed leaves its lock, and every later one that needs it fails.
fn delete_locks(repository: &Path) -> Res<()> {
    Command::new("find")
        .arg(repository)
        .args(["-name", "*.lock", "-delete"])
        .output()?;
    Ok(())
}

/// Files that Git ignores stay, as they hold packages and build caches. Those where the results go do not, or
/// an earlier job's results would come back with this one's. Git fetches again what no ref leads to, so most
/// worktrees have one of their own. A clean-up in the background would be stopped with the job, and leave more behind
/// each time.
pub fn check_out(settings: &Settings, folder: &Path, source: &Source) -> Res<()> {
    let commit = &source.commit;
    std::fs::create_dir_all(folder)?;
    delete_locks(&folder.join(".git"))?;
    let git = at(folder);
    git.run(&["init", "--quiet"])?;
    git.run(&["config", "gc.autoDetach", "false"])?;
    git.fetch(settings, commit, "code")?;
    let from = wire::fingerprint(&source.top.display().to_string()).rem_euclid(OFFERED);
    git.run(&["update-ref", &format!("refs/caribou/{from:x}"), commit])?;
    let git = without_filters(&git);
    let last = std::fs::metadata(folder.join(".git/index")).and_then(|index| index.modified());
    let since = last.map_or(SAME_TIME, |at| at.elapsed().unwrap_or_default());
    if since < SAME_TIME && git.run(&["diff", "--quiet", commit]).is_err() {
        std::thread::sleep(SAME_TIME - since);
    }
    git.run(&["checkout", "--quiet", "--force", "-B", "caribou", commit])?;
    git.run(&["clean", "-ffd", "--quiet"])?;
    if !source.out.is_empty() {
        let clean = ["--literal-pathspecs", "clean", "-ffdx", "--quiet", "--"];
        let out = source.out.iter().map(String::as_str);
        git.run(&clean.into_iter().chain(out).collect::<Vec<_>>())?;
    }
    Ok(())
}

/// Older versions cannot leave attributes out, and would be found out only when a job's results are saved.
pub fn check_git() -> Res<()> {
    let found = at(Path::new("/")).run(&["--attr-source=HEAD", "version"]);
    let why = |e| format!("Caribou needs Git 2.41 or newer: {e}");
    Ok(found.map(drop).map_err(why)?)
}

/// Reads no attributes, so that results arrive exactly as they were made.
fn exactly<'a>(git: &Git<'a>) -> Res<Git<'a>> {
    let empty = git.run(&["hash-object", "-w", "-t", "tree", "/dev/null"])?;
    let mut git = without_filters(git);
    let source = format!("--attr-source={empty}");
    let more = [&source, "--literal-pathspecs", "-c", "core.autocrlf=false"];
    git.options.extend(more.map(String::from));
    Ok(git)
}

pub fn send_results(settings: &Settings, folder: &Path, paths: &[&str]) -> Res<String> {
    let index = folder.join(".git/caribou-index");
    let _ = std::fs::remove_file(&index);
    let git = exactly(&Git {
        index: Some(&index),
        ..at(folder)
    })?;
    git.run(&[&["add", "--force", "--"], paths].concat())?;
    let added = git.bytes(&["ls-files", "--stage"])?;
    let mut added = added.split(|b| *b == b'\n');
    if added.any(|entry| entry.starts_with(SUBMODULE.as_bytes())) {
        return Err("they hold a Git repository of their own".into());
    }
    let tree = git.run(&["write-tree"])?;
    let commit = git.run(&["commit-tree", &tree, "-m", "caribou"])?;
    git.send(settings, &commit, "results")?;
    let pruned = folder.join(".git/caribou-pruned");
    let last = std::fs::metadata(&pruned).and_then(|marker| marker.modified());
    let day = Duration::from_millis(wire::DAY_MS);
    if !last.is_ok_and(|at| at.elapsed().is_ok_and(|age| age < day))
        && delete_unneeded(folder).is_ok()
    {
        let _ = File::create(pruned);
    }
    Ok(commit)
}

/// What was changed here while the job ran is nowhere else.
fn check_no_edit_is_lost(git: &Git, edited: &HashSet<PathBuf>) -> Res<()> {
    let differ = git.files(&["--modified"])?;
    let Some(lost) = differ.intersection(edited).next() else {
        return Ok(());
    };
    let lost = git.folder.join(lost);
    let lost = lost.display();
    Err(
        format!("{lost} has changed here since the job was sent: move it, then attach again")
            .into(),
    )
}

/// A command that replaced a folder or a link must not do so here, where it may hold other work.
fn check_nothing_is_replaced(git: &Git) -> Res<()> {
    let mut seen = HashSet::new();
    for name in git.bytes(&["ls-files", "-z"])?.split(|b| *b == 0) {
        let path = Path::new(OsStr::from_bytes(name));
        for (depth, part) in path.ancestors().enumerate() {
            if part.as_os_str().is_empty() || !seen.insert(part.to_path_buf()) {
                break;
            }
            let here = git.folder.join(part);
            let differs = |found: Metadata| found.is_dir() != (depth > 0);
            if here.symlink_metadata().is_ok_and(differs) {
                let here = here.display();
                return Err(format!(
                    "{here} is in the way of the results: move it, then attach again"
                )
                .into());
            }
        }
    }
    Ok(())
}

pub fn top(folder: &Path) -> Res<PathBuf> {
    let top = at(folder).run(&["rev-parse", "--show-toplevel"])?;
    Ok(top.into())
}

type FilePath = Vec<u8>;
type FileContent = Vec<u8>;
pub type Brought = HashMap<FilePath, FileContent>;

/// Each part of a job has its own results, and the last to come back must not silently replace the others.
fn check_parts_agree(git: &Git, commit: &str, out: &[&String], before: &mut Brought) -> Res<()> {
    let mut args = vec!["--literal-pathspecs", "ls-tree", "-r", "-z", commit, "--"];
    args.extend(out.iter().map(|path| path.as_str()));
    for line in git.bytes(&args)?.split(|b| *b == 0) {
        let mut halves = line.splitn(2, |b| *b == b'\t');
        let (Some(content), Some(path)) = (halves.next(), halves.next()) else {
            continue;
        };
        let other = before.insert(path.into(), content.into());
        if other.is_some_and(|other| other != content) {
            let path = String::from_utf8_lossy(path);
            return Err(format!(
                "another part brought back a different {path}: the command must put {PART} in its name"
            )
            .into());
        }
    }
    Ok(())
}

pub fn bring_back<'a>(
    settings: &Settings,
    top: &Path,
    commit: &str,
    source: &'a Source,
    before: &mut Brought,
) -> Res<Vec<&'a String>> {
    let args = [
        "rev-parse",
        "--path-format=absolute",
        "--git-path",
        "caribou-results",
    ];
    let index = PathBuf::from(format!("{}-{}", at(top).run(&args)?, std::process::id()));
    let apart = index.with_extension("objects");
    std::fs::create_dir_all(&apart)?;
    let git = Git {
        index: Some(&index),
        apart: Some(&apart),
        borrowed: &objects(top)?,
        ..at(top)
    };
    git.fetch(settings, commit, "results")?;
    let there = |path: &&String| {
        let args = ["--literal-pathspecs", "ls-tree", commit, "--", path];
        git.bytes(&args).is_ok_and(|found| !found.is_empty())
    };
    let there: Vec<&String> = source.out.iter().filter(there).collect();
    if there.is_empty() {
        return Ok(there);
    }
    check_parts_agree(&git, commit, &there, before)?;
    let from = format!("--source={commit}");
    let mut restore = vec!["restore", &from, "--worktree", "--overlay", "--"];
    restore.extend(there.iter().map(|path| path.as_str()));
    let mut sent = vec!["--literal-pathspecs", "reset", "--quiet", "--no-refresh"];
    sent.extend([&source.commit, "--"]);
    sent.extend(there.iter().map(|path| path.as_str()));
    let done = git
        .run(&sent)
        .or_else(|_| {
            git.fetch(settings, &source.commit, "code")?;
            git.run(&sent)
        })
        .and_then(|_| without_filters(&git).files(&["--modified"]))
        .and_then(|edited| {
            let git = exactly(&git)?;
            git.run(&["read-tree", commit])?;
            check_nothing_is_replaced(&git)?;
            check_no_edit_is_lost(&git, &edited)?;
            git.run(&restore)
        });
    let _ = std::fs::remove_file(&index);
    folder::delete(&apart)?;
    done?;
    Ok(there)
}

pub fn open_store(store: &Path) -> Res<()> {
    std::fs::create_dir_all(store)?;
    delete_locks(store)?;
    at(store).run(&["init", "--quiet", "--bare"])?;
    Ok(())
}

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

/// One Git for all of them, since each on its own rewrites the file that holds packed refs.
pub fn forget(store: &Path, names: &[String]) -> Res<()> {
    let mut child = at(store)
        .command(&["update-ref", "--stdin"])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let lines: String = names.iter().map(|n| format!("delete {n}\n")).collect();
    let mut input = child.stdin.take().ok_or("git stdin")?;
    let told = input.write_all(lines.as_bytes());
    drop(input);
    let done = child.wait_with_output()?;
    if !done.status.success() {
        let said = String::from_utf8_lossy(&done.stderr);
        return Err(format!("git update-ref: {}", said.trim()).into());
    }
    Ok(told?)
}

/// Git itself does so only once there are many, however large they are. What is new may still be arriving.
pub fn delete_unneeded(folder: &Path) -> Res<()> {
    let args = ["prune", "--expire=1.day.ago"];
    at(folder).run(&args).map(drop)
}

pub fn repack(store: &Path) -> Res<()> {
    delete_unneeded(store)?;
    let options = [
        "core.fsync=all",
        "repack.updateServerInfo=false",
        "pack.threads=1",
        "pack.windowMemory=100m",
    ];
    let git = Git {
        options: options.map(|o| ["-c".into(), o.into()]).concat(),
        ..at(store)
    };
    git.run(&["gc", "--quiet", "--prune=1.day.ago"]).map(drop)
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
    let service = service.into();
    wire::write_request(&stream, &Request::Git(protocol::Git { service }))?;
    let sending = stream.try_clone()?;
    std::thread::spawn(move || {
        pump(std::io::stdin(), &sending);
        let _ = sending.shutdown(Shutdown::Write);
    });
    pump(&stream, std::io::stdout());
    Ok(())
}

/// Git leaves out only what was committed. With `--shallow` it leaves out everything the machine already has.
const LEAVE_OUT_MORE: &str =
    r#"uploadpack.packObjectsHook=f() { shift 2; git pack-objects --shallow "$@"; }; f"#;

/// Git refuses what is larger than the room there is. It takes 0 for no limit.
pub fn serve(store: &Path, service: &str, room: u64, input: BufReader<TcpStream>) -> Res<()> {
    if !["upload-pack", "receive-pack"].contains(&service) {
        return Err("unknown Git service".into());
    }
    let stream = input.get_ref().try_clone()?;
    stream.set_read_timeout(Some(STALLED))?;
    stream.set_write_timeout(Some(STALLED))?;
    let mut child = Command::new("git")
        .env("GIT_PROTOCOL", "version=2")
        .arg("-c")
        .arg(format!("receive.maxInputSize={}", room.max(1)))
        .args(["-c", LEAVE_OUT_MORE])
        .args(["-c", "core.fsync=committed"])
        .args(["-c", "core.fsyncMethod=batch"])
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

pub fn setup_script(folder: &Path) -> Res<String> {
    let Ok(text) = std::fs::read_to_string(folder.join("t3.json")) else {
        return Ok(String::new());
    };
    let project: Project = serde_json::from_str(&text).map_err(|e| format!("t3.json: {e}"))?;
    let setup = project.scripts.into_iter().find(|s| s.for_a_new_copy);
    Ok(setup.map_or(String::new(), |script| script.command))
}

pub fn start_afresh(folder: &Path) -> Res<()> {
    at(folder).run(&["clean", "-ffdx", "--quiet"]).map(|_| ())
}
