use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::net::{TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicU8, AtomicU32, Ordering};
use std::time::{Duration, Instant};

const KERNEL: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/lean/.lake/build/bin/poolkernel"
);
static NEXT: AtomicU32 = AtomicU32::new(0);

const CUT: u8 = 0;
const GOOD: u8 = 1;
const BAD: u8 = 2;

/// Passes one message on. A bad link loses requests, loses replies, repeats and delays.
fn carry(mut near: TcpStream, port: u32, mode: u8, number: usize) -> Option<()> {
    let mut request = String::new();
    let mut input = BufReader::new(near.try_clone().ok()?);
    input.read_line(&mut request).ok()?;
    if request.contains(r#""do":"git""#) {
        let refused = mode == CUT || (mode == BAD && number % 5 < 3);
        let mut far = TcpStream::connect(format!("127.0.0.1:{port}")).ok()?;
        far.write_all(request.as_bytes()).ok()?;
        let mut back = far.try_clone().ok()?;
        std::thread::spawn(move || {
            let _ = std::io::copy(&mut back, &mut near);
            let _ = near.shutdown(std::net::Shutdown::Both);
        });
        if !refused {
            let _ = std::io::copy(&mut input, &mut far);
        }
        return far.shutdown(std::net::Shutdown::Write).ok();
    }
    let deliver = |request: &str| {
        let mut far = TcpStream::connect(format!("127.0.0.1:{port}")).ok()?;
        far.write_all(request.as_bytes()).ok()?;
        let mut reply = String::new();
        BufReader::new(far).read_line(&mut reply).ok()?;
        Some(reply)
    };
    let fault = if mode == BAD { number % 6 } else { 5 };
    match (mode, fault) {
        (CUT, _) | (_, 0) => {}
        (_, 1) => drop(deliver(&request)),
        (_, 2) => {
            let reply = deliver(&request)?;
            deliver(&request);
            near.write_all(reply.as_bytes()).ok()?;
        }
        (_, 3) => {
            drop(near);
            std::thread::sleep(Duration::from_millis(700));
            deliver(&request);
        }
        _ => near.write_all(deliver(&request)?.as_bytes()).ok()?,
    }
    Some(())
}

fn systemctl(args: &[&str]) -> String {
    let out = Command::new("systemctl")
        .arg("--user")
        .args(args)
        .output()
        .unwrap();
    String::from_utf8(out.stdout).unwrap()
}

fn git(folder: &Path, args: &[&str]) {
    let who = ["-c", "user.name=test", "-c", "user.email=test"];
    let mut command = Command::new("git");
    command.current_dir(folder).args(who).args(args);
    assert!(command.status().unwrap().success());
}

struct Pool {
    dir: PathBuf,
    tag: String,
    port: u32,
    children: Vec<Child>,
}

impl Pool {
    fn start() -> Pool {
        Pool::with(json!({}))
    }
    fn with(machine: Value) -> Pool {
        let mut pool = Pool::coordinator(&[machine], 30);
        pool.worker(0);
        pool
    }
    fn coordinator(machines: &[Value], scale: u32) -> Pool {
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        let tag = format!("t{}x{number}", std::process::id());
        let dir = std::env::temp_dir().join(format!("pool-{tag}"));
        std::fs::create_dir_all(&dir).unwrap();
        let port = 20000 + (std::process::id() * 10 + number) % 10000;
        let machines: serde_json::Map<String, Value> = machines
            .iter()
            .enumerate()
            .map(|(i, machine)| {
                let mut machine = machine.clone();
                if machine["vram_mb"].is_null() {
                    machine["vram_mb"] = 0.into();
                }
                (format!("{tag}w{i}"), machine)
            })
            .collect();
        let settings = json!({"listen": format!("127.0.0.1:{port}"), "kernel": KERNEL, "data": "data",
            "keep_days": 30, "give_up_after": 3, "clock_error_seconds": 60,
            "hold_after_minutes": 2, "ram_reserve_mb": 0, "disk_reserve_mb": 0, "load_step_percent": 10, "owner_gone_after_minutes": 1, "machines": machines, "suspect_after_heartbeats": 4, "worker_hang_seconds": 80,
            "forget_copy_after_days": 30, "largest_result_mb": 1,
            "default_job": {"cores": 1, "ram_mb": 64, "vram_mb": 0}, "time_scale": scale});
        std::fs::write(dir.join("settings.json"), settings.to_string()).unwrap();
        let mut pool = Pool {
            dir,
            tag,
            port,
            children: Vec::new(),
        };
        pool.spawn(&["coordinator"]);
        pool.wait("coordinator", |p| p.run(&["status"]).0);
        pool
    }
    fn kill_coordinator(&mut self) {
        self.children[0].kill().unwrap();
        self.children[0].wait().unwrap();
    }
    fn restart_coordinator(&mut self) {
        self.children[0] = self
            .command(&["coordinator"])
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
    }
    fn kill_kernel(&self) {
        let parent = self.children[0].id().to_string();
        Command::new("pkill")
            .args(["-KILL", "-P", &parent])
            .status()
            .unwrap();
    }
    fn count(&self, filter: &str) -> usize {
        let sql = format!("SELECT count(*) FROM jobs WHERE {filter}");
        self.db()
            .query_row(&sql, [], |r| r.get::<_, u32>(0))
            .unwrap() as usize
    }
    fn db(&self) -> rusqlite::Connection {
        rusqlite::Connection::open(self.dir.join("data/pool.db")).unwrap()
    }
    fn name(&self, worker: usize) -> String {
        format!("{}w{worker}", self.tag)
    }
    fn worker(&mut self, worker: usize) {
        let name = self.name(worker);
        assert!(self.run(&["worker", &name]).0);
        self.wait("worker", |p| p.is_up(worker));
    }
    fn is_up(&self, worker: usize) -> bool {
        let name = self.name(worker);
        self.run(&["status"])
            .1
            .lines()
            .any(|l| l.contains(&name) && l.contains(" up "))
    }
    /// Starts a worker that reaches the coordinator only through the returned link.
    fn worker_on_a_link(&mut self, worker: usize) -> Arc<AtomicU8> {
        let link = Arc::new(AtomicU8::new(GOOD));
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let path = self.dir.join("settings.json");
        let mut settings: Value =
            serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
        settings["listen"] = listener.local_addr().unwrap().to_string().into();
        std::fs::write(self.linked(worker), settings.to_string()).unwrap();
        let (mode, port) = (link.clone(), self.port);
        std::thread::spawn(move || {
            for (number, near) in listener.incoming().flatten().enumerate() {
                let mode = mode.load(Ordering::Relaxed);
                std::thread::spawn(move || carry(near, port, mode, number));
            }
        });
        let started = self
            .command(&["worker", &self.name(worker)])
            .env("POOL_SETTINGS", self.linked(worker))
            .output()
            .unwrap();
        assert!(started.status.success());
        self.wait("worker", |p| p.is_up(worker));
        link
    }
    fn linked(&self, worker: usize) -> PathBuf {
        self.dir.join(format!("linked{worker}.json"))
    }
    fn signal_worker(&self, worker: usize, signal: &str) {
        let unit = format!("poolworker-{}.service", self.name(worker));
        systemctl(&["kill", &format!("--signal={signal}"), &unit]);
    }
    fn command(&self, args: &[&str]) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_pool"));
        c.args(args)
            .current_dir(&self.dir)
            .env_remove("T3CODE_THREAD_ID")
            .env("POOL_SETTINGS", self.dir.join("settings.json"));
        c
    }
    fn spawn(&mut self, args: &[&str]) {
        let child = self.command(args).stdout(Stdio::null()).spawn().unwrap();
        self.children.push(child);
    }
    fn run(&self, args: &[&str]) -> (bool, String) {
        let out = self.command(args).output().unwrap();
        (out.status.success(), String::from_utf8(out.stdout).unwrap())
    }
    fn send(&self, message: &Value) -> Value {
        let mut stream = TcpStream::connect(format!("127.0.0.1:{}", self.port)).unwrap();
        stream.write_all(format!("{message}\n").as_bytes()).unwrap();
        let mut answer = String::new();
        BufReader::new(stream).read_line(&mut answer).unwrap();
        serde_json::from_str(&answer).unwrap()
    }
    /// A project with a committed file, an ignored one, and changes that are not committed.
    fn project(&self) -> PathBuf {
        let folder = self.dir.join("project");
        std::fs::create_dir_all(folder.join("part")).unwrap();
        git(&folder, &["init", "--quiet"]);
        std::fs::write(folder.join(".gitignore"), "made\ncache\n").unwrap();
        std::fs::write(folder.join("part/file"), "old\n").unwrap();
        std::fs::write(folder.join("gone"), "").unwrap();
        git(&folder, &["add", "--all"]);
        git(&folder, &["commit", "--quiet", "-m", "first"]);
        std::fs::write(folder.join("part/file"), "new\n").unwrap();
        std::fs::write(folder.join("part/untracked"), "").unwrap();
        std::fs::write(folder.join("cache"), "").unwrap();
        std::fs::remove_file(folder.join("gone")).unwrap();
        folder
    }
    /// `pool run` in a folder: its exit code, what it printed, and what pool said about it.
    fn run_in(&self, folder: &Path, args: &[&str]) -> (i32, String, String) {
        let mut command = self.command(&[&["run"], args].concat());
        let out = command.current_dir(folder).output().unwrap();
        (
            out.status.code().unwrap(),
            String::from_utf8(out.stdout).unwrap(),
            String::from_utf8(out.stderr).unwrap(),
        )
    }
    fn set(&self, key: &str, value: Value) {
        let path = self.dir.join("settings.json");
        let mut settings: Value =
            serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
        settings[key] = value;
        std::fs::write(path, settings.to_string()).unwrap();
    }
    fn lose_database(&mut self) {
        self.kill_coordinator();
        for file in ["pool.db", "pool.db-wal", "pool.db-shm"] {
            let _ = std::fs::remove_file(self.dir.join("data").join(file));
        }
        self.restart_coordinator();
    }
    fn submit(&self, args: &[&str]) -> String {
        self.submit_from("", args)
    }
    fn submit_from(&self, thread: &str, args: &[&str]) -> String {
        let mut command = self.command(&[&["submit"], args].concat());
        if !thread.is_empty() {
            command.env("T3CODE_THREAD_ID", thread);
        }
        let out = command.output().unwrap();
        assert!(out.status.success());
        String::from_utf8(out.stdout)
            .unwrap()
            .trim()
            .strip_prefix("job ")
            .unwrap()
            .into()
    }
    fn wait(&self, what: &str, done: impl Fn(&Pool) -> bool) {
        let begun = Instant::now();
        while !done(self) {
            assert!(
                begun.elapsed() < Duration::from_secs(20),
                "{what}: {}",
                self.run(&["status"]).1
            );
            std::thread::sleep(Duration::from_millis(50));
        }
    }
    fn wait_for(&self, job: &str, state: &str) -> String {
        self.wait(state, |p| {
            p.run(&["status", job])
                .1
                .lines()
                .next()
                .unwrap_or("")
                .contains(state)
        });
        self.run(&["status", job]).1
    }
    fn units(&self) -> String {
        let pattern = format!("pool-{}w*", self.tag);
        let out = Command::new("systemctl")
            .args([
                "--user",
                "list-units",
                "--all",
                "--plain",
                "--no-legend",
                &pattern,
            ])
            .output()
            .unwrap();
        String::from_utf8(out.stdout).unwrap()
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        for child in &mut self.children {
            let _ = child.kill();
            let _ = child.wait();
        }
        systemctl(&["stop", &format!("poolworker-{}w*.service", self.tag)]);
        let pattern = format!("pool-{}w*.scope", self.tag);
        let _ = Command::new("systemctl")
            .args(["--user", "kill", "--signal=KILL", &pattern])
            .output();
        let _ = Command::new("systemctl")
            .args(["--user", "reset-failed", &pattern])
            .output();
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.dir);
        }
    }
}

/// Returns the moment events are saved, which is before the coordinator can answer.
fn wait_for_saves(db: &rusqlite::Connection, saves: i64) {
    let last = || -> i64 {
        db.query_row("SELECT coalesce(max(id), 0) FROM events", [], |r| r.get(0))
            .unwrap()
    };
    let (first, begun) = (last(), Instant::now());
    while last() < first + saves && begun.elapsed() < Duration::from_millis(500) {}
}

/// Records each start in a result too, and any moment two copies of a job overlap. Every fourth job is killed once.
fn tracked_script(pool: &Pool, seconds: f32) -> String {
    let dir = pool.dir.display().to_string();
    format!(
        "exec 9> {dir}/lock-$POOL_JOB; flock -n 9 || echo >> {dir}/overlap
         echo $POOL_JOB-$POOL_ATTEMPT | tee made >> {dir}/started; sleep {seconds}
         test $((POOL_JOB % 4)) != 0 || test $POOL_ATTEMPT -ge 1 || kill -KILL $$"
    )
}

fn submit_with_code(pool: &Pool, folder: &Path, script: &str) {
    let mut command = pool.command(&["submit", "--out", "made", "--", "sh", "-c", script]);
    let status = command.current_dir(folder).stdout(Stdio::null()).status();
    assert!(status.unwrap().success());
}

fn assert_results_are_from_the_attempt_that_finished(pool: &Pool, folder: &Path, jobs: usize) {
    for job in 1..=jobs as i64 {
        assert!(pool.run(&["attach", &job.to_string()]).0);
        let finished: i64 = pool
            .db()
            .query_row(
                "SELECT attempt FROM attempts WHERE job = ?1 AND how = 'completed'",
                [job],
                |r| r.get(0),
            )
            .unwrap();
        let made = std::fs::read_to_string(folder.join("made")).unwrap();
        assert_eq!(made, format!("{job}-{finished}\n"));
    }
}

fn assert_no_attempt_ran_twice(pool: &Pool) -> usize {
    let started = std::fs::read_to_string(pool.dir.join("started")).unwrap();
    let distinct: std::collections::HashSet<&str> = started.lines().collect();
    assert_eq!(
        started.lines().count(),
        distinct.len(),
        "an attempt started twice: {started}"
    );
    assert!(
        !pool.dir.join("overlap").exists(),
        "two copies overlapped: {started}"
    );
    distinct.len()
}

fn lines(path: &Path) -> usize {
    std::fs::read_to_string(path).map_or(0, |s| s.lines().count())
}

#[test]
fn a_job_runs_once_and_its_output_is_kept() {
    let pool = Pool::start();
    let mark = pool.dir.join("ran");
    let script = format!("echo run >> {}; echo hello; sleep 1", mark.display());
    let request = json!({"do": "submit", "request": "k", "submitter": "s", "project": "p",
        "command": ["sh", "-c", script], "needs": {"cores": 1, "ram_mb": 64}});
    let job = pool.send(&request)["job"].to_string();
    assert_eq!(job, pool.send(&request)["job"].to_string());
    let status = pool.wait_for(&job, "completed");
    assert!(status.contains("tail: hello"), "{status}");
    std::thread::sleep(Duration::from_secs(3));
    assert_eq!(lines(&mark), 1);
    assert_eq!(pool.units(), "");
}

#[test]
fn many_short_jobs_each_run_once() {
    let pool = Pool::start();
    let mark = pool.dir.join("ran");
    let script = format!("echo $POOL_JOB-$POOL_ATTEMPT >> {}", mark.display());
    let jobs: Vec<String> = (0..20)
        .map(|_| pool.submit(&["--", "sh", "-c", &script]))
        .collect();
    for job in &jobs {
        pool.wait_for(job, "completed");
    }
    std::thread::sleep(Duration::from_secs(2));
    assert_eq!(lines(&mark), jobs.len());
}

#[test]
fn cancel_stops_the_whole_job() {
    let pool = Pool::start();
    let job = pool.submit(&[
        "--",
        "sh",
        "-c",
        "trap '' TERM; setsid sleep 600 & sleep 600",
    ]);
    pool.wait("start", |p| p.units().contains("running"));
    assert!(pool.run(&["cancel", &job]).0);
    pool.wait_for(&job, "cancelled");
    pool.wait("stop", |p| p.units().is_empty());
    pool.kill_kernel();
    pool.wait("kernel back", |p| p.run(&["status"]).0);
    assert_history_gives_saved_state(&pool);
}

#[test]
fn a_job_that_is_always_killed_is_given_up() {
    let pool = Pool::start();
    let job = pool.submit(&["--", "sh", "-c", "kill -KILL $$"]);
    let status = pool.wait_for(&job, "gave up");
    assert!(status.contains("fails: 3"), "{status}");
}

#[test]
fn a_command_that_exits_with_an_error_is_finished() {
    let pool = Pool::start();
    let mark = pool.dir.join("ran");
    let script = format!("echo >> {}; echo broken; exit 7", mark.display());
    let job = pool.submit(&["--", "sh", "-c", &script]);
    let status = pool.wait_for(&job, "failed");
    assert!(
        status.contains("exit: 7") && status.contains("tail: broken"),
        "{status}"
    );
    std::thread::sleep(Duration::from_secs(2));
    assert_eq!(lines(&mark), 1);
}

fn assert_history_gives_saved_state(pool: &Pool) {
    let db = pool.db();
    let (saved, last): (String, i64) = db
        .query_row("SELECT json, last_event FROM state", [], |r| {
            Ok((r.get(0)?, r.get(1)?))
        })
        .unwrap();
    let mut kernel = Command::new(KERNEL)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = kernel.stdin.take().unwrap();
    let mut output = BufReader::new(kernel.stdout.take().unwrap());
    let mut state = Value::Null;
    let mut query = db
        .prepare("SELECT now, event FROM events WHERE id <= ?1 ORDER BY id")
        .unwrap();
    let mut rows = query.query([last]).unwrap();
    while let Some(row) = rows.next().unwrap() {
        let event: Value = serde_json::from_str(&row.get::<_, String>(1).unwrap()).unwrap();
        writeln!(
            input,
            "{}",
            json!({"now": row.get::<_, i64>(0).unwrap(), "state": state, "event": event})
        )
        .unwrap();
        let mut line = String::new();
        output.read_line(&mut line).unwrap();
        state = serde_json::from_str::<Value>(&line).unwrap()["state"].take();
    }
    assert_eq!(state, serde_json::from_str::<Value>(&saved).unwrap());
    drop(input);
    kernel.wait().unwrap();
}

#[test]
fn jobs_run_side_by_side_until_the_machine_is_full() {
    let pool = Pool::with(json!({"cores": 2}));
    let jobs: Vec<String> = (0..3).map(|_| pool.submit(&["--", "sleep", "3"])).collect();
    pool.wait("two running", |p| p.units().matches("running").count() == 2);
    assert!(pool.run(&["status", &jobs[2]]).1.contains("waiting"));
    pool.wait_for(&jobs[2], "completed");
}

#[test]
fn a_large_job_is_not_starved_by_small_ones() {
    let pool = Pool::with(json!({"cores": 2}));
    let small = || pool.submit(&["--", "sleep", "2"]);
    small();
    let large = pool.submit(&["--cores", "2", "--", "true"]);
    pool.wait("large job finished", |p| {
        small();
        std::thread::sleep(Duration::from_millis(700));
        p.run(&["status", &large]).1.contains("completed")
    });
    assert!(pool.run(&["status"]).1.contains("waiting"));
}

#[test]
fn a_retried_job_keeps_its_place() {
    let pool = Pool::with(json!({"cores": 1}));
    let order = pool.dir.join("order");
    let first = format!(
        "echo first >> {}; test $POOL_ATTEMPT = 1 || kill -KILL $$",
        order.display()
    );
    let second = format!("echo second >> {}", order.display());
    pool.submit(&["--", "sh", "-c", &first]);
    let last = pool.submit(&["--", "sh", "-c", &second]);
    pool.wait_for(&last, "completed");
    assert_eq!(
        std::fs::read_to_string(order).unwrap(),
        "first\nfirst\nsecond\n"
    );
}

#[test]
fn a_job_no_machine_can_run_says_so() {
    let pool = Pool::with(json!({"vram_mb": 6000}));
    let folder = pool.project();
    let submitted = pool
        .command(&["submit", "--vram-mb", "6001", "--", "true"])
        .current_dir(folder.join("part"))
        .env("T3CODE_THREAD_ID", "a-thread")
        .status();
    assert!(submitted.unwrap().success());
    let job = "1".to_string();
    let status = pool.wait_for(&job, "too big for any machine");
    assert!(status.contains("submitter: a-thread"), "{status}");
    let project = format!("project: {}\n", folder.display());
    assert!(status.contains(&project), "{status}");
}

#[test]
fn a_killed_job_runs_again() {
    let pool = Pool::start();
    let job = pool.submit(&[
        "--cores",
        "2",
        "--",
        "sh",
        "-c",
        "test $POOL_ATTEMPT = 1 || sleep 600",
    ]);
    pool.wait("start", |p| p.units().contains("running"));
    let unit = format!("pool-{}-{job}-0.scope", pool.name(0));
    assert_eq!(
        systemctl(&["show", "--property=CPUWeight", "--value", &unit]).trim(),
        "200"
    );
    systemctl(&["kill", "--signal=KILL", &unit]);
    assert!(pool.wait_for(&job, "completed").contains("fails: 1"));
}

/// The job ignores requests to stop, and has a child in another session.
fn jobs_stop_with_a_worker_sent(signal: &str) {
    let pool = Pool::start();
    let script = "test $POOL_ATTEMPT != 0 && exit; trap '' TERM; setsid sleep 600 & sleep 600";
    let job = pool.submit(&["--", "sh", "-c", script]);
    let first = format!("pool-{}-{job}-0.scope", pool.name(0));
    pool.wait("start", |_| {
        systemctl(&["is-active", &first]).trim() == "active"
    });
    pool.signal_worker(0, signal);
    pool.wait("stopped", |_| {
        systemctl(&["is-active", &first]).trim() != "active"
    });
    assert!(pool.wait_for(&job, "completed").contains("fails: 0"));
}

#[test]
fn a_killed_worker_takes_its_jobs_down_and_comes_back() {
    jobs_stop_with_a_worker_sent("KILL");
}

#[test]
fn a_frozen_worker_takes_its_jobs_down_and_comes_back() {
    jobs_stop_with_a_worker_sent("STOP");
}

#[test]
fn a_job_over_its_memory_is_stopped_without_hurting_others() {
    let pool = Pool::with(json!({"cores": 2}));
    let neighbour = pool.submit(&["--", "sleep", "3"]);
    let greedy = pool.submit(&["--", "python3", "-c", "x = bytearray(300 * 1024 * 1024)"]);
    let status = pool.wait_for(&greedy, "out of memory");
    assert!(
        status.contains("more memory than it booked (64 MB)") && status.contains("fails: 0"),
        "{status}"
    );
    assert!(pool.wait_for(&neighbour, "completed").contains("fails: 0"));
}

#[test]
fn threads_take_turns_when_the_machine_is_full() {
    let pool = Pool::with(json!({"cores": 1}));
    let order = pool.dir.join("order");
    let submit = |who: &str| {
        let script = format!("echo {who} >> {}; sleep 1", order.display());
        pool.submit_from(who, &["--", "sh", "-c", &script])
    };
    let many: Vec<String> = (0..3).map(|_| submit("many")).collect();
    submit("one");
    pool.wait_for(&many[2], "completed");
    assert_eq!(
        std::fs::read_to_string(&order).unwrap(),
        "many\none\nmany\nmany\n"
    );
}

#[test]
fn an_unreachable_machine_loses_its_job_only_after_stopping_it() {
    let mut pool = Pool::coordinator(&[json!({}), json!({})], 120);
    let link = pool.worker_on_a_link(0);
    pool.worker(1);
    let (lock, overlap) = (pool.dir.join("job"), pool.dir.join("overlap"));
    let script = format!(
        "exec 9> {}; flock -n 9 || {{ echo >> {}; exit 1; }}; test $POOL_ATTEMPT != 0 || sleep 600",
        lock.display(),
        overlap.display()
    );
    let job = pool.submit(&["--", "sh", "-c", &script]);
    pool.wait("start", |p| p.units().contains("running"));

    link.store(CUT, Ordering::Relaxed);
    pool.wait("suspect", |p| p.run(&["status"]).1.contains("suspect"));
    let other = pool.submit(&["--", "sleep", "1"]);
    pool.wait_for(&other, &format!("placed on {}", pool.name(1)));
    assert!(
        pool.units()
            .contains(&format!("pool-{}-{job}-0", pool.name(0)))
    );

    let status = pool.wait_for(&job, "completed");
    assert!(
        status.contains(&pool.name(1)) && !overlap.exists(),
        "{status}"
    );
    link.store(GOOD, Ordering::Relaxed);
    pool.wait("back", |p| p.is_up(0));
}

#[test]
fn jobs_without_a_gpu_leave_the_gpu_machine_until_last() {
    let mut pool = Pool::coordinator(
        &[
            json!({"cores": 1, "vram_mb": 6000}),
            json!({"cores": 1, "vram_mb": 0}),
        ],
        30,
    );
    pool.worker(0);
    pool.worker(1);
    for machine in [1, 0] {
        let job = pool.submit(&["--", "sleep", "600"]);
        pool.wait_for(&job, &format!("placed on {}", pool.name(machine)));
    }
}

#[test]
fn a_job_that_ends_while_the_coordinator_is_down_is_still_recorded() {
    let mut pool = Pool::start();
    let mark = pool.dir.join("ran");
    let job = pool.submit(&[
        "--",
        "sh",
        "-c",
        &format!("echo >> {}; sleep 1", mark.display()),
    ]);
    pool.wait("start", |_| lines(&mark) == 1);
    pool.kill_coordinator();
    pool.wait("end", |p| p.units().is_empty());
    pool.restart_coordinator();
    assert!(pool.wait_for(&job, "completed").contains("fails: 0"));
    assert_eq!(lines(&mark), 1);
}

#[test]
fn an_unanswered_submit_can_be_repeated_safely() {
    let mut pool = Pool::start();
    pool.kill_coordinator();
    let listener = TcpListener::bind(format!("127.0.0.1:{}", pool.port)).unwrap();
    let client = pool
        .command(&["submit", "--", "true"])
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut first = String::new();
    BufReader::new(listener.accept().unwrap().0)
        .read_line(&mut first)
        .unwrap();
    drop(listener);
    pool.restart_coordinator();
    let printed = client.wait_with_output().unwrap().stdout;
    assert_eq!(String::from_utf8(printed).unwrap(), "job 1\n");
    pool.send(&serde_json::from_str(&first).unwrap());
    assert_eq!(pool.count("1"), 1);
}

#[test]
fn killing_the_coordinator_and_kernel_at_any_moment_loses_nothing() {
    const JOBS: usize = 16;
    let mut pool = Pool::coordinator(&[json!({"cores": 2}), json!({"cores": 2})], 30);
    pool.worker(0);
    pool.worker(1);
    let script = tracked_script(&pool, 0.3);
    let mut clients: Vec<Child> = Vec::new();
    let db = pool.db();
    let begun = Instant::now();
    let mut round = 0;
    while round < 30 || pool.count("outcome = 'completed'") < JOBS {
        assert!(
            begun.elapsed() < Duration::from_secs(40),
            "{}",
            pool.run(&["status"]).1
        );
        for _ in 0..(JOBS - clients.len()).min(3) {
            let mut client = pool.command(&["submit", "--", "sh", "-c", &script]);
            client.stdout(Stdio::null()).stderr(Stdio::null());
            clients.push(client.spawn().unwrap());
        }
        wait_for_saves(&db, 1 + round % 4);
        if round % 3 == 0 {
            pool.kill_kernel();
        } else {
            pool.kill_coordinator();
            pool.restart_coordinator();
        }
        round += 1;
    }
    for mut client in clients {
        assert!(client.wait().unwrap().success());
    }
    assert_eq!(assert_no_attempt_ran_twice(&pool), JOBS + JOBS / 4);
    assert_eq!(pool.count("1"), JOBS);
    pool.kill_coordinator();
    assert_history_gives_saved_state(&pool);
}

#[test]
fn a_late_join_does_not_take_back_running_jobs() {
    let pool = Pool::start();
    let mark = pool.dir.join("ran");
    let script = format!("echo >> {}; sleep 2", mark.display());
    let job = pool.submit(&["--", "sh", "-c", &script]);
    pool.wait("start", |_| lines(&mark) == 1);
    let late = json!({"do": "join", "worker": pool.name(0), "capacity": {"cores": 8, "ram_mb": 8000, "local": 8}, "joins": 0});
    pool.send(&late);
    pool.wait_for(&job, "completed");
    assert_eq!(lines(&mark), 1, "the running job was started again");
}

#[test]
fn jobs_run_after_the_database_is_lost() {
    let mut pool = Pool::start();
    let first = pool.submit(&["--", "echo", "from the lost database"]);
    pool.wait_for(&first, "completed");
    pool.lose_database();
    pool.wait("worker back", |p| p.is_up(0));
    let again = pool.submit(&["--", "echo", "new"]);
    assert_eq!(first, again);
    let status = pool.wait_for(&again, "completed");
    assert!(status.ends_with("tail: new\n"), "{status}");
}

#[test]
fn a_job_from_a_lost_database_cannot_write_into_a_new_one() {
    let mut pool = Pool::start();
    let old = pool.submit(&["--", "sh", "-c", "while :; do echo old; sleep 0.02; done"]);
    pool.wait("old output", |p| {
        p.run(&["status", &old]).1.contains("tail: old\nold")
    });
    pool.lose_database();
    let new = pool.submit(&["--", "echo", "new"]);
    assert_eq!(old, new);
    pool.wait_for(&new, "completed");
    let saved = std::fs::read(pool.dir.join(format!("data/job-output/{new}-0.log"))).unwrap();
    assert_eq!(String::from_utf8_lossy(&saved), "new\n");
}

#[test]
fn a_job_starts_while_a_large_output_is_still_being_sent() {
    let pool = Pool::start();
    let mark = pool.dir.join("written");
    let script = format!(
        "head -c 300000000 /dev/zero | tr '\\0' a; echo > {}",
        mark.display()
    );
    let large = pool.submit(&["--", "sh", "-c", &script]);
    pool.wait("all written", |_| mark.exists());
    std::thread::sleep(Duration::from_millis(500));
    let small = pool.submit(&["--", "true"]);
    pool.wait_for(&small, "completed");
    assert!(pool.run(&["status", &large]).1.contains("placed on"));
}

#[test]
fn finished_jobs_do_not_slow_requests() {
    let pool = Pool::coordinator(&[], 30);
    let quickest = || {
        let time = |_| {
            let begun = Instant::now();
            pool.submit(&["--", "true"]);
            begun.elapsed()
        };
        (0..5).map(time).min().unwrap()
    };
    let before = quickest();
    pool.db()
        .execute_batch(
            "WITH RECURSIVE n(i) AS (SELECT 1000 UNION ALL SELECT i + 1 FROM n WHERE i < 300000)
             INSERT INTO jobs (id, request, submitter, project, command, submitted, outcome, closed)
             SELECT i, 'old' || i, 'thread' || i % 500, 'p', '[\"true\"]', i, 'completed', i FROM n",
        )
        .unwrap();
    let after = quickest();
    assert!(
        after < before * 3 + Duration::from_millis(20),
        "{before:?} then {after:?}"
    );
}

#[test]
fn output_arrives_while_a_job_runs_and_is_exact() {
    let pool = Pool::start();
    let script = "echo early; sleep 2; head -c 700000 /dev/urandom | tee $0; sleep 0.2; echo end >> $0; echo end";
    let copy = pool.dir.join("copy");
    let job = pool.submit(&["--", "sh", "-c", script, copy.to_str().unwrap()]);
    pool.wait("early output", |p| {
        let status = p.run(&["status", &job]).1;
        status.contains("placed on") && status.contains("tail: early")
    });
    pool.wait("end", |p| p.count("outcome = 'completed'") == 1);
    let saved = std::fs::read(pool.dir.join(format!("data/job-output/{job}-0.log"))).unwrap();
    let written = std::fs::read(copy).unwrap();
    pool.send(&json!({"do": "output", "worker": pool.name(0), "job": 1, "attempt": 0, "at": 0, "text": "early\n"}));
    assert!(saved == std::fs::read(pool.dir.join(format!("data/job-output/{job}-0.log"))).unwrap());
    assert!(saved == [b"early\n", written.as_slice()].concat());
    let left =
        std::fs::read_dir(pool.dir.join("data").join(pool.name(0)).join("attempts")).unwrap();
    assert_eq!(left.count(), 0);
}

#[test]
fn lost_late_and_repeated_messages_cost_nothing_but_time() {
    const JOBS: usize = 16;
    let machine = json!({"cores": 2});
    let mut pool = Pool::coordinator(&[machine.clone(), machine], 30);
    for worker in 0..2 {
        pool.worker_on_a_link(worker).store(BAD, Ordering::Relaxed);
    }
    let (script, folder) = (tracked_script(&pool, 0.3), pool.project());
    for _ in 0..JOBS {
        submit_with_code(&pool, &folder, &script);
    }
    pool.wait("all completed", |p| {
        p.count("outcome = 'completed'") == JOBS
    });
    assert_eq!(assert_no_attempt_ran_twice(&pool), JOBS + JOBS / 4);
    assert_results_are_from_the_attempt_that_finished(&pool, &folder, JOBS);
}

#[test]
fn a_random_mix_of_every_fault_still_finishes_every_job() {
    const JOBS: usize = 16;
    let seed = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    println!("seed {seed}");
    let mut state = seed as u64 | 1;
    let mut random = |below: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % below) as usize
    };
    let machine = json!({"cores": 2});
    let mut pool = Pool::coordinator(&[machine.clone(), machine], 30);
    let links = [pool.worker_on_a_link(0), pool.worker_on_a_link(1)];
    let (script, folder) = (tracked_script(&pool, 1.5), pool.project());
    for _ in 0..JOBS {
        submit_with_code(&pool, &folder, &script);
    }
    let db = pool.db();
    let mut killable = 1;
    for _ in 0..25 {
        let worker = random(2);
        match random(6) {
            0 | 1 => links[worker].store(random(3) as u8, Ordering::Relaxed),
            2 => {
                pool.kill_coordinator();
                pool.restart_coordinator();
            }
            3 => pool.kill_kernel(),
            4 => {
                pool.signal_worker(worker, ["KILL", "STOP"][random(2)]);
            }
            _ => {
                if let Some(unit) = pool.units().split_whitespace().next()
                    && killable > 0
                {
                    killable -= 1;
                    Command::new("systemctl")
                        .args(["--user", "kill", "--signal=KILL", unit])
                        .status()
                        .unwrap();
                }
            }
        }
        wait_for_saves(&db, 1 + random(6) as i64);
    }
    for link in &links {
        link.store(GOOD, Ordering::Relaxed);
    }
    pool.wait("all completed", |p| p.count("closed IS NOT NULL") == JOBS);
    assert_no_attempt_ran_twice(&pool);
    assert_eq!(
        pool.count("outcome = 'completed'"),
        JOBS,
        "{}",
        pool.run(&["status"]).1
    );
    assert_results_are_from_the_attempt_that_finished(&pool, &folder, JOBS);
    pool.kill_coordinator();
    assert_history_gives_saved_state(&pool);
}

#[test]
fn run_sends_the_code_as_it_is_and_brings_results_back() {
    let pool = Pool::start();
    let folder = pool.project();
    let setup = json!({"scripts": [{"name": "Dev", "command": "false"},
        {"name": "Setup", "command": "echo setting up; echo >> cache", "runOnWorktreeCreate": true}]});
    std::fs::write(folder.join("t3.json"), setup.to_string()).unwrap();
    let script = "cat file; ls; ls ..; wc -l < ../cache; touch left; mkdir -p ../made/deep
        printf '1\\r\\n' > ../made/deep/result; echo changed > file; exit 3";
    let args = [
        "--out", "../made", "--out", "file", "--", "sh", "-c", script,
    ];
    let (code, shown, said) = pool.run_in(&folder.join("part"), &args);
    assert_eq!(code, 3, "{shown}{said}");
    let expected = "setting up\nnew\nfile\nuntracked\ncache\npart\nt3.json\n1\n";
    assert_eq!(shown, expected, "{said}");
    let read = |path: &str| std::fs::read_to_string(folder.join(path)).unwrap();
    assert_eq!(read("made/deep/result"), "1\r\n");
    assert_eq!(read("part/file"), "changed\n");
    assert!(!folder.join("part/left").exists());

    let (code, shown, said) = pool.run_in(&folder, &["--", "sh", "-c", "ls . part; wc -l < cache"]);
    let expected = ".:\ncache\nmade\npart\nt3.json\n\npart:\nfile\nuntracked\n1\n";
    assert_eq!((code, shown.as_str()), (0, expected), "{said}");
    let staged = Command::new("git")
        .args(["diff", "--cached", "--name-only"])
        .current_dir(&folder)
        .output()
        .unwrap();
    assert!(staged.stdout.is_empty(), "the project's index changed");
}

#[test]
fn a_failed_setup_is_reported_and_tried_again() {
    let pool = Pool::start();
    let folder = pool.project();
    let setup = |command: &str| {
        let config = json!({"scripts": [{"command": command, "runOnWorktreeCreate": true}]});
        std::fs::write(folder.join("t3.json"), config.to_string()).unwrap();
    };
    setup("exit 5");
    let (code, shown, _) = pool.run_in(&folder, &["--", "echo", "ran"]);
    assert_eq!(code, 5);
    assert!(shown.contains("the setup script in t3.json failed") && !shown.contains("ran\n"));
    setup("echo ready");
    let (code, shown, _) = pool.run_in(&folder, &["--", "echo", "ran"]);
    assert_eq!((code, shown.as_str()), (0, "ready\nran\n"));
}

#[test]
fn jobs_at_the_same_time_never_share_a_copy() {
    let pool = Pool::with(json!({"cores": 2}));
    let folder = pool.project();
    let script = "test ! -e cache; echo $?; touch cache; sleep 2; pwd";
    let run = || pool.run_in(&folder, &["--", "sh", "-c", script]).1;
    let (first, second) = std::thread::scope(|s| {
        let (a, b) = (s.spawn(run), s.spawn(run));
        (a.join().unwrap(), b.join().unwrap())
    });
    assert!(first.starts_with("0\n") && second.starts_with("0\n") && first != second);
    assert!(run().starts_with("1\n"), "a free copy was not used again");
}

#[test]
fn a_job_outlives_whoever_follows_it() {
    let mut pool = Pool::start();
    let folder = pool.project();
    let script = "echo one; sleep 2; echo two; echo result > made";
    let mut run = pool
        .command(&["run", "--out", "made", "--", "sh", "-c", script])
        .current_dir(&folder)
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut line = String::new();
    BufReader::new(run.stdout.take().unwrap())
        .read_line(&mut line)
        .unwrap();
    assert_eq!(line, "one\n");
    run.kill().unwrap();
    run.wait().unwrap();
    pool.wait_for("1", "completed");
    assert!(!folder.join("made").exists());

    pool.kill_coordinator();
    let attach = pool
        .command(&["attach", "1"])
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    std::thread::sleep(Duration::from_millis(300));
    pool.restart_coordinator();
    let out = attach.wait_with_output().unwrap();
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "one\ntwo\n");
    let made = folder.join("made");
    assert_eq!(std::fs::read_to_string(&made).unwrap(), "result\n");

    std::fs::write(&made, "edited since").unwrap();
    assert!(pool.run(&["attach", "1"]).0);
    assert_eq!(std::fs::read_to_string(&made).unwrap(), "edited since");
}

#[test]
fn only_the_attempt_that_finished_gives_results() {
    let pool = Pool::start();
    let folder = pool.project();
    let script = "echo $POOL_ATTEMPT | tee made; test $POOL_ATTEMPT = 1 || kill -KILL $$";
    let (code, shown, said) = pool.run_in(&folder, &["--out", "made", "--", "sh", "-c", script]);
    assert_eq!((code, shown.as_str()), (0, "0\n1\n"), "{said}");
    assert!(said.contains("ended early (killed)"), "{said}");
    assert_eq!(std::fs::read_to_string(folder.join("made")).unwrap(), "1\n");
}

#[test]
fn a_result_that_is_too_large_stays_where_it_was_made() {
    let pool = Pool::start();
    let folder = pool.project();
    let script = "head -c 2000000 /dev/zero > made";
    let (code, shown, _) = pool.run_in(&folder, &["--out", "made", "--", "sh", "-c", script]);
    assert_eq!(code, 0);
    assert!(!folder.join("made").exists());
    let kept = shown.trim().rsplit(' ').next().unwrap();
    let size = Path::new(kept).join("made").metadata().unwrap().len();
    assert_eq!(size, 2000000, "{shown}");
}

#[test]
fn every_attempt_is_measured_and_logged() {
    let pool = Pool::start();
    let script = "test $POOL_ATTEMPT = 1 || kill -KILL $$
        exec python3 -c 'import time; x = b\"1\" * (40 << 20); time.sleep(1)'";
    let job = pool.submit(&["--", "sh", "-c", script]);
    pool.wait_for(&job, "completed");
    let db = pool.db();
    let mut query = db
        .prepare("SELECT how, exit, run_ms, peak_mb, cpu_ms, busy_percent, machine FROM attempts")
        .unwrap();
    type Row = (String, i64, i64, i64, i64, i64, String);
    let rows: Vec<Row> = query
        .query_map([], |r| {
            Ok((
                r.get(0)?,
                r.get(1)?,
                r.get(2)?,
                r.get(3)?,
                r.get(4)?,
                r.get(5)?,
                r.get(6)?,
            ))
        })
        .unwrap()
        .map(Result::unwrap)
        .collect();
    let [killed, completed] = rows.as_slice() else {
        panic!("{rows:?}")
    };
    assert!(killed.0 == "killed" && killed.1 == -1, "{rows:?}");
    assert!(completed.0 == "completed" && completed.1 == 0, "{rows:?}");
    assert!((1000..3000).contains(&completed.2), "{rows:?}");
    assert!((40..64).contains(&completed.3), "{rows:?}");
    assert!(completed.4 > 0 && completed.5 <= 100, "{rows:?}");
    assert_eq!(completed.6, pool.name(0));
}

#[test]
fn an_attempt_that_cannot_start_does_not_end_the_worker() {
    let pool = Pool::with(json!({"cores": 2}));
    let running = pool.submit(&["--", "sleep", "4"]);
    pool.wait("start", |p| p.units().contains("running"));
    let copies = pool.dir.join("data").join(pool.name(0)).join("copies");
    let aside = copies.with_file_name("aside");
    std::fs::rename(&copies, &aside).unwrap();
    std::fs::write(&copies, "").unwrap();
    let job = pool.submit(&["--", "true"]);
    let status = pool.wait_for(&job, "gave up");
    assert!(status.contains("could not start"), "{status}");
    std::fs::remove_file(&copies).unwrap();
    std::fs::rename(&aside, &copies).unwrap();
    assert!(pool.wait_for(&running, "completed").contains("fails: 0"));
}

#[test]
fn unused_copies_and_sent_code_are_deleted() {
    let mut pool = Pool::coordinator(&[json!({})], 30);
    pool.set("forget_copy_after_days", 0.into());
    pool.set("keep_days", 0.into());
    pool.worker(0);
    let folder = pool.project();
    assert_eq!(pool.run_in(&folder, &["--", "touch", "cache"]).0, 0);
    assert_eq!(
        pool.run_in(&folder, &["--", "test", "!", "-e", "cache"]).0,
        0
    );
    std::thread::sleep(Duration::from_secs(1));
    pool.kill_coordinator();
    pool.restart_coordinator();
    pool.wait("coordinator", |p| p.run(&["status"]).0);
    let refs = Command::new("git")
        .args(["for-each-ref"])
        .current_dir(pool.dir.join("data/code.git"))
        .output()
        .unwrap();
    assert_eq!(String::from_utf8(refs.stdout).unwrap(), "");
}

#[test]
fn an_idle_machine_starts_a_job_at_once() {
    let pool = Pool::coordinator(&[json!({})], 1);
    let name = pool.name(0);
    assert!(pool.run(&["worker", &name]).0);
    pool.wait("worker", |p| p.is_up(0));
    let folder = pool.project();
    pool.run_in(&folder, &["--", "true"]);
    let begun = Instant::now();
    assert_eq!(pool.run_in(&folder, &["--", "true"]).0, 0);
    let took = begun.elapsed();
    println!("took {took:?}");
    assert!(took < Duration::from_secs(3), "{took:?}");
}

/// Joins as a machine that only exists in messages, and says how busy it is.
fn pretend_machine(pool: &Pool, worker: usize, capacity: Value, load: Value) {
    let name = pool.name(worker);
    pool.send(&json!({"do": "join", "joins": 0, "worker": name, "capacity": capacity}));
    pool.send(&json!({"do": "renew", "worker": name, "running": [], "load": load}));
}

fn load(busy: u32, ram: u32, disk: u32) -> Value {
    json!({"busy_percent": busy, "ram_free_mb": ram, "disk_free_mb": disk})
}

#[test]
fn a_job_goes_to_the_least_busy_machine_with_room() {
    let pool = Pool::coordinator(&[], 1);
    pool.set("disk_reserve_mb", 1000.into());
    let mut pool = pool;
    pool.kill_coordinator();
    pool.restart_coordinator();
    pool.wait("coordinator", |p| p.run(&["status"]).0);
    let size = json!({"cores": 10, "ram_mb": 8000, "local": 10});
    pretend_machine(&pool, 0, size.clone(), load(90, 8000, 9000));
    pretend_machine(&pool, 1, size.clone(), load(20, 8000, 9000));
    pretend_machine(&pool, 2, size.clone(), load(0, 100, 9000));
    pretend_machine(&pool, 3, size, load(0, 8000, 900));
    let place = |args: &[&str]| {
        let job = pool.submit(&[args, &["--ram-mb", "500", "--", "true"]].concat());
        let status = pool.run(&["status", &job]).1;
        (0..4).find(|w| status.lines().next().unwrap().contains(&pool.name(*w)))
    };
    assert_eq!(place(&["--cores", "3"]), Some(1));
    assert_eq!(place(&["--cores", "7"]), Some(1));
    assert_eq!(place(&[]), Some(0), "a full machine was chosen");
    let shown = pool.run(&["status"]).1;
    assert!(shown.contains("90% busy, 8000 MB of memory"), "{shown}");
}

#[test]
fn jobs_submitted_together_spread_over_idle_machines() {
    let pool = Pool::coordinator(&[], 1);
    for _ in 0..4 {
        pool.submit(&["--", "true"]);
    }
    let size = json!({"cores": 4, "ram_mb": 8000, "local": 4});
    for worker in 0..2 {
        pretend_machine(&pool, worker, size.clone(), load(0, 8000, 9000));
    }
    for _ in 0..4 {
        pool.submit(&["--", "true"]);
    }
    let shown = pool.run(&["status"]).1;
    for worker in 0..2 {
        let on = format!("placed on {}", pool.name(worker));
        assert_eq!(shown.matches(&on).count(), 4, "{shown}");
    }
}

#[test]
fn a_job_can_name_its_machine() {
    let pool = Pool::coordinator(&[], 1);
    let small = json!({"cores": 1, "ram_mb": 8000, "local": 1});
    let large = json!({"cores": 4, "ram_mb": 8000, "local": 4});
    pretend_machine(&pool, 0, small, load(90, 8000, 9000));
    pretend_machine(&pool, 1, large, load(0, 8000, 9000));
    let name = pool.name(0);
    let state = |job: &str| {
        pool.run(&["status", job])
            .1
            .lines()
            .next()
            .unwrap()
            .to_string()
    };
    let first = pool.submit(&["--on", &name, "--", "true"]);
    assert!(state(&first).contains(&format!("placed on {name}")));
    let second = pool.submit(&["--on", &name, "--", "true"]);
    assert!(state(&second).contains("waiting"), "it went elsewhere");
    let third = pool.submit(&["--on", &name, "--cores", "2", "--", "true"]);
    assert!(state(&third).contains(&format!("too big for {name}")));
    assert!(!pool.run(&["submit", "--on", "nowhere", "--", "true"]).0);
}

/// Stands in for the system's record of who is at the keyboard.
fn seat(pool: &Pool, idle: &str) {
    let since = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap();
    let text = format!("IdleHint={idle}\nIdleSinceHint={}\n", since.as_micros());
    std::fs::write(pool.dir.join("seat.new"), text).unwrap();
    std::fs::rename(pool.dir.join("seat.new"), pool.dir.join("seat")).unwrap();
}

#[test]
fn a_machine_drops_its_jobs_when_its_owner_returns() {
    let yields = json!({"yields_to_owner": true});
    let mut pool = Pool::coordinator(&[yields, json!({})], 30);
    let script = format!("#!/bin/sh\ncat {}/seat\n", pool.dir.display());
    let fake = pool.dir.join("bin/loginctl");
    std::fs::create_dir(pool.dir.join("bin")).unwrap();
    std::fs::write(&fake, script).unwrap();
    std::fs::set_permissions(&fake, PermissionsExt::from_mode(0o755)).unwrap();
    let path = format!(
        "{}/bin:{}",
        pool.dir.display(),
        std::env::var("PATH").unwrap()
    );
    let start = |p: &Pool| {
        let name = p.name(0);
        let done = p.command(&["worker", &name]).env("PATH", &path).output();
        assert!(done.unwrap().status.success());
    };
    let state = |p: &Pool, state: &str| {
        let shown = p.run(&["status"]).1;
        shown
            .lines()
            .any(|l| l.contains(&p.name(0)) && l.contains(state))
    };
    seat(&pool, "yes");
    start(&pool);
    pool.wait("up", |p| state(p, " up "));
    let script = "trap '' TERM; test $POOL_ATTEMPT != 0 || sleep 600";
    let job = pool.submit(&["--", "sh", "-c", script]);
    pool.wait("start", |p| p.units().contains("running"));

    seat(&pool, "no");
    pool.wait("owner", |p| state(p, " ownerBusy "));
    assert_eq!(
        pool.units().matches(".scope").count(),
        0,
        "reported before it stopped"
    );
    assert!(pool.run(&["status", &job]).1.contains("waiting"));
    pool.signal_worker(0, "KILL");
    std::thread::sleep(Duration::from_secs(3));
    assert!(state(&pool, " ownerBusy "), "a restart forgot the owner");

    pool.worker(1);
    let status = pool.wait_for(&job, "completed");
    assert!(
        status.contains(&pool.name(1)) && status.contains("fails: 0"),
        "{status}"
    );
    let how = "SELECT how FROM attempts WHERE attempt = 0";
    let how: String = pool.db().query_row(how, [], |r| r.get(0)).unwrap();
    assert_eq!(how, "its machine's owner came back");

    seat(&pool, "yes");
    let left = Instant::now();
    pool.wait("up", |p| state(p, " up "));
    assert!(
        left.elapsed() > Duration::from_millis(1500),
        "it did not wait"
    );
}
