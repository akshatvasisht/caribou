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
    "/lean/.lake/build/bin/cariboukernel"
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
        let dir = std::env::temp_dir().join(format!("caribou-{tag}"));
        std::fs::create_dir_all(&dir).unwrap();
        let port = (0..)
            .map(|step| 20000 + (std::process::id() * 10 + number + step * 100) % 10000)
            .find(|port| TcpListener::bind(format!("127.0.0.1:{port}")).is_ok())
            .unwrap();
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
            "keep_results_days": 30, "give_up_after_failures": 3, "give_up_after_lost_machines": 10, "first_retry_after_seconds": 60, "avoid_bad_machine_minutes": 10, "largest_clock_error_seconds": 60,
            "keep_machine_clear_after_minutes": 2, "ram_reserve_mb": 0, "disk_reserve_mb": 0, "equal_load_within_percent": 10, "owner_gone_after_minutes": 1,
            "learn_from_runs": 5, "spare_memory_percent": 30, "machines": machines, "avoid_after_missed_heartbeats": 4, "restart_after_silent_seconds": 80,
            "keep_unused_copies_days": 30, "largest_result_mb": 1, "most_time_saving_percent": 50,
            "default_job": {"cores": 1, "ram_mb": 64, "vram_mb": 0}, "time_scale": scale});
        std::fs::write(dir.join("settings.json"), settings.to_string()).unwrap();
        let mut pool = Pool {
            dir,
            tag,
            port,
            children: Vec::new(),
        };
        pool.spawn(&["coordinator", "here"]);
        pool.wait("coordinator", |p| p.run(&["status"]).0);
        pool
    }
    fn kill_coordinator(&mut self) {
        self.children[0].kill().unwrap();
        self.children[0].wait().unwrap();
    }
    fn restart_coordinator(&mut self) {
        self.children[0] = self
            .command(&["coordinator", "here"])
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
    }
    fn service(&self) -> String {
        format!("cariboucoordinator-{}.service", self.port)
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
        rusqlite::Connection::open(self.dir.join("data/caribou.db")).unwrap()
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
            .env("CARIBOU_SETTINGS", self.linked(worker))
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
        let unit = format!("caribouworker-{}.service", self.name(worker));
        systemctl(&["kill", &format!("--signal={signal}"), &unit]);
    }
    fn command(&self, args: &[&str]) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_caribou"));
        c.args(args)
            .current_dir(&self.dir)
            .env_remove("T3CODE_THREAD_ID")
            .env("CARIBOU_SETTINGS", self.dir.join("settings.json"));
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
    /// `caribou run` in a folder: its exit code, what it printed, and what pool said about it.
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
    fn restart_with(&mut self, settings: Value) {
        for (key, value) in settings.as_object().unwrap() {
            self.set(key, value.clone());
        }
        self.kill_coordinator();
        self.restart_coordinator();
        self.wait("coordinator", |p| p.run(&["status"]).0);
    }
    fn lose_database(&mut self) {
        self.kill_coordinator();
        for file in ["caribou.db", "caribou.db-wal", "caribou.db-shm"] {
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
        let pattern = format!("caribou-{}w*", self.tag);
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
        systemctl(&["stop", &format!("caribouworker-{}w*.service", self.tag)]);
        systemctl(&["stop", &self.service()]);
        let pattern = format!("caribou-{}w*.scope", self.tag);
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
        "exec 9> {dir}/lock-$CARIBOU_JOB; flock -n 9 || echo >> {dir}/overlap
         echo $CARIBOU_JOB-$CARIBOU_ATTEMPT | tee made >> {dir}/started; sleep {seconds}
         test $((CARIBOU_JOB % 4)) != 0 || test $CARIBOU_ATTEMPT -ge 1 || kill -KILL $$"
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
fn cancel_stops_the_whole_job() {
    let pool = Pool::start();
    let script = "trap '' TERM; setsid sleep 600 & sleep 600";
    let job = pool.submit(&["--cores", "2", "--", "sh", "-c", script]);
    pool.wait("start", |p| p.units().contains("running"));
    let unit = format!("caribou-{}-{job}-0.scope", pool.name(0));
    let weight = systemctl(&["show", "--property=CPUWeight", "--value", &unit]);
    assert_eq!(weight.trim(), "200");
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

/// The job ignores requests to stop, and has a child in another session.
#[test]
fn a_frozen_worker_takes_its_jobs_down_and_comes_back() {
    let pool = Pool::start();
    let script = "test $CARIBOU_ATTEMPT != 0 && exit; trap '' TERM; setsid sleep 600 & sleep 600";
    let job = pool.submit(&["--", "sh", "-c", script]);
    let first = format!("caribou-{}-{job}-0.scope", pool.name(0));
    pool.wait("start", |_| {
        systemctl(&["is-active", &first]).trim() == "active"
    });
    pool.signal_worker(0, "STOP");
    pool.wait("stopped", |_| {
        systemctl(&["is-active", &first]).trim() != "active"
    });
    assert!(pool.wait_for(&job, "completed").contains("fails: 0"));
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
    let (script, folder) = (tracked_script(&pool, 1.0), pool.project());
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
    std::fs::write(folder.join(".gitattributes"), "made/** text\n").unwrap();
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
    let blamed = "outcome = 'failed' AND (SELECT fault FROM attempts) = 'job'";
    assert_eq!(pool.count(blamed), 1);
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
fn ordinary_projects_of_every_shape_arrive() {
    use std::os::unix::ffi::OsStrExt;
    let pool = Pool::start();
    let folder = pool.project();
    let odd = std::ffi::OsStr::from_bytes(b"caf\xe9");
    std::fs::write(folder.join(odd), "").unwrap();
    std::fs::write(folder.join(".gitattributes"), "secret filter=shift\n").unwrap();
    std::fs::write(folder.join("secret"), "hello\n").unwrap();
    git(&folder, &["config", "filter.shift.clean", "tr a-y b-z"]);
    git(&folder, &["config", "filter.shift.smudge", "tr b-z a-y"]);
    git(&folder, &["add", "--all"]);
    git(&folder, &["commit", "--quiet", "-m", "second"]);
    let (code, shown, said) = pool.run_in(&folder, &["--", "cat", "secret"]);
    assert_eq!((code, shown.as_str()), (0, "hello\n"), "{said}");

    std::fs::remove_file(folder.join("cache")).unwrap();
    std::fs::create_dir(folder.join("cache")).unwrap();
    let ignored = folder.join("cache");
    let (code, shown, said) = pool.run_in(&ignored, &["--", "echo", "here"]);
    assert_eq!((code, shown.as_str()), (0, "here\n"), "{said}");

    let shallow = pool.dir.join("a:shallow");
    let from = format!("file://{}", folder.display());
    let to = shallow.display().to_string();
    git(&pool.dir, &["clone", "--quiet", "--depth=1", &from, &to]);
    let (code, shown, said) = pool.run_in(&shallow, &["--", "cat", "part/file"]);
    assert_eq!((code, shown.as_str()), (0, "new\n"), "{said}");
    let abandoned = shallow.join(format!(".git/caribou-index-{}", u32::MAX));
    std::fs::write(&abandoned, "").unwrap();
    let allow = ["-c", "protocol.file.allow=always", "submodule", "--quiet"];
    git(&shallow, &[&allow[..], &["add", &from, "lib"]].concat());
    std::fs::write(shallow.join("lib/part/file"), "newer\n").unwrap();
    let (code, shown, said) = pool.run_in(&shallow, &["--", "cat", "lib/part/file"]);
    assert_eq!((code, shown.as_str()), (0, "newer\n"), "{said}");

    assert!(!abandoned.exists());

    let refused = pool.command(&["status"]).arg(odd).output().unwrap();
    assert_eq!(refused.status.code(), Some(125));
}

#[test]
fn a_command_that_reopens_its_output_loses_none() {
    let pool = Pool::start();
    let script =
        "echo one; sleep 1; echo two > /dev/stderr; echo three | tee /dev/stderr; echo four";
    let (code, shown, said) = pool.run_in(&pool.dir, &["--", "sh", "-c", script]);
    assert_eq!(
        (code, shown.as_str()),
        (0, "one\ntwo\nthree\nthree\nfour\n"),
        "{said}"
    );
}

#[test]
fn a_copy_that_cannot_be_cleaned_does_not_stop_the_next_job() {
    let pool = Pool::start();
    let folder = pool.project();
    let lock = "mkdir -p left/deep; echo > left/deep/file; chmod 555 left/deep left .";
    let empty = pool.dir.join("empty");
    std::fs::create_dir(&empty).unwrap();
    for place in [&folder, &empty] {
        assert_eq!(pool.run_in(place, &["--", "sh", "-c", lock]).0, 0);
        let (code, shown, said) = pool.run_in(place, &["--", "sh", "-c", "ls -d left"]);
        assert_eq!((code, shown.contains("left\n")), (2, false), "{said}");
    }
    assert_eq!(pool.run_in(&folder, &["--", "touch", "cache"]).0, 0);
    let args = ["--resume", "cache/save", "--", "echo", "fine"];
    assert_eq!(pool.run_in(&folder, &args).0, 0);
    let trash = pool.dir.join("data").join(pool.name(0)).join("trash");
    pool.wait("trash to be deleted", |_| {
        std::fs::read_dir(&trash).is_ok_and(|mut d| d.next().is_none())
    });
}

#[test]
fn a_command_whose_results_cannot_be_sent_is_still_finished() {
    let pool = Pool::start();
    let folder = pool.project();
    let ran = pool.dir.join("ran");
    let count = format!("echo >> {}; ", ran.display());
    for (path, script, says) in [
        (
            "link/x",
            "mkdir real; echo > real/x; ln -s real link; exit 3",
            "stays on",
        ),
        ("lib", "git init -q lib; echo > lib/a; exit 3", "stays on"),
        (
            "lib",
            "git init -q lib; cd lib; git -c user.name=a -c user.email=a commit -q --allow-empty -m a; echo > a; exit 3",
            "stays on",
        ),
        ("none", "mkdir none; exit 3", "empty"),
    ] {
        std::fs::write(&ran, "").unwrap();
        let script = count.clone() + script;
        let (code, shown, said) = pool.run_in(&folder, &["--out", path, "--", "sh", "-c", &script]);
        assert_eq!((code, lines(&ran)), (3, 1), "{path}: {shown}{said}");
        assert!(shown.contains(says), "{path}: {shown}");
        assert!(!said.contains("brought back"), "{path}: {said}");
    }
}

#[test]
fn results_never_replace_a_link_or_a_folder_with_something_else() {
    let pool = Pool::start();
    let folder = pool.project();
    let far = pool.dir.join("far");
    std::fs::create_dir(&far).unwrap();
    std::os::unix::fs::symlink(&far, folder.join("made")).unwrap();
    let args = [
        "--out",
        "made/new",
        "--",
        "sh",
        "-c",
        "mkdir -p made; echo > made/new",
    ];
    let (code, _, said) = pool.run_in(&folder, &args);
    assert_eq!(code, 125, "{said}");
    assert!(folder.join("made").is_symlink());

    std::fs::remove_file(folder.join("cache")).unwrap();
    std::fs::create_dir(folder.join("cache")).unwrap();
    std::fs::write(folder.join("cache/notes"), "").unwrap();
    let args = [
        "--out",
        "cache",
        "--",
        "sh",
        "-c",
        "rm -rf cache; echo > cache",
    ];
    let (code, _, said) = pool.run_in(&folder, &args);
    assert_eq!(code, 125, "{said}");
    assert!(folder.join("cache/notes").exists());

    std::fs::remove_dir_all(folder.join("cache")).unwrap();
    let (code, _, said) = {
        let out = pool
            .command(&["attach", "2"])
            .current_dir(&folder)
            .output()
            .unwrap();
        (
            out.status.code(),
            (),
            String::from_utf8(out.stderr).unwrap(),
        )
    };
    assert_eq!(code, Some(0), "{said}");
    assert!(folder.join("cache").is_file());
}

#[test]
fn results_of_a_deleted_worktree_arrive_at_the_top_of_another() {
    let pool = Pool::start();
    let folder = pool.project();
    let gone = pool.dir.join("gone");
    git(
        &folder,
        &["worktree", "add", "--quiet", &gone.display().to_string()],
    );
    let submit = ["submit", "--out", "made", "--", "sh", "-c", "echo > made"];
    let out = pool.command(&submit).current_dir(&gone).output().unwrap();
    assert!(out.status.success());
    pool.wait_for("1", "completed");
    std::fs::remove_dir_all(&gone).unwrap();
    let mut attach = pool.command(&["attach", "1"]);
    let attached = attach.current_dir(folder.join("part")).status().unwrap();
    assert!(attached.success());
    assert!(folder.join("made").exists());
}

#[test]
fn a_worker_that_cannot_see_its_jobs_stops_them_all() {
    let mut pool = Pool::coordinator(&[json!({})], 30);
    let (tools, broken) = (pool.dir.join("tools"), pool.dir.join("broken"));
    std::fs::create_dir(&tools).unwrap();
    let script = format!(
        "#!/bin/sh\n[ -e {} ] && exit 1\nPATH=${{PATH#*:}} exec systemctl \"$@\"\n",
        broken.display()
    );
    std::fs::write(tools.join("systemctl"), script).unwrap();
    let all = std::fs::Permissions::from_mode(0o755);
    std::fs::set_permissions(tools.join("systemctl"), all).unwrap();
    let path = format!("{}:{}", tools.display(), std::env::var("PATH").unwrap());
    let mut start = pool.command(&["worker", &pool.name(0)]);
    assert!(start.env("PATH", path).output().unwrap().status.success());
    pool.wait("worker", |p| p.is_up(0));
    let beats = pool.dir.join("beats");
    let script = format!("while sleep 0.1; do echo >> {}; done", beats.display());
    let job = pool.submit(&["--", "sh", "-c", &script]);
    pool.wait("the job", |_| lines(&beats) > 2);
    std::fs::write(&broken, "").unwrap();
    pool.run(&["cancel", &job]);
    std::thread::sleep(Duration::from_secs(3));
    let before = lines(&beats);
    std::thread::sleep(Duration::from_secs(1));
    assert_eq!(lines(&beats), before, "it still runs");
    std::fs::remove_file(&broken).unwrap();
    pool.children.truncate(1);
}

#[test]
fn submodules_and_large_files_arrive_whole() {
    let pool = Pool::start();
    let library = pool.project();
    let folder = pool.dir.join("app");
    std::fs::create_dir(&folder).unwrap();
    git(&folder, &["init", "--quiet"]);
    let from = library.display().to_string();
    let allow = ["-c", "protocol.file.allow=always", "submodule", "--quiet"];
    git(&folder, &[&allow[..], &["add", &from, "lib"]].concat());
    let lfs = "*.bin filter=lfs diff=lfs merge=lfs -text\n";
    std::fs::write(folder.join(".gitattributes"), lfs).unwrap();
    std::fs::write(folder.join("old.bin"), "old\n").unwrap();
    let old = std::fs::File::options()
        .append(true)
        .open(folder.join("old.bin"));
    let hour_ago = std::time::SystemTime::now() - Duration::from_secs(3600);
    old.unwrap().set_modified(hour_ago).unwrap();
    git(&folder, &["lfs", "install", "--local"]);
    git(&folder, &["add", "--all"]);
    git(&folder, &["commit", "--quiet", "-m", "first"]);
    std::fs::write(folder.join("new.bin"), "new\n").unwrap();
    std::fs::write(folder.join("lib/part/file"), "changed\n").unwrap();
    std::fs::write(folder.join("lib/added"), "added\n").unwrap();
    let script =
        "cat old.bin new.bin lib/part/file lib/added; test ! -e lib/cache && echo made > lib/made";
    let args = ["--out", "lib/made", "--", "sh", "-c", script];
    for _ in 0..2 {
        std::fs::write(folder.join("lib/cache"), "").unwrap();
        let (_, printed, said) = pool.run_in(&folder, &args);
        assert_eq!(printed, "old\nnew\nchanged\nadded\n", "{said}");
        let made = std::fs::read_to_string(folder.join("lib/made"));
        assert_eq!(made.unwrap(), "made\n");
    }
    let staged = Command::new("git")
        .args(["-C", &folder.display().to_string(), "diff", "--cached"])
        .output()
        .unwrap();
    assert!(staged.stdout.is_empty(), "the real index changed");
}

#[test]
fn a_repeated_submit_is_one_job_and_a_save_cut_off_is_not_kept() {
    let pool = Pool::coordinator(&[], 1);
    pretend_machine(
        &pool,
        0,
        json!({"cores": 1, "ram_mb": 100, "local": 1}),
        json!({}),
    );
    let submit = json!({"do": "submit", "command": ["true"], "submitter": "s", "project": "p",
        "request": "same", "needs": {}, "source": null});
    assert_eq!(pool.send(&submit)["job"], 1);
    assert_eq!(pool.send(&submit)["job"], 1);
    pool.wait_for("1", "placed");
    for (sent, kept) in [
        ("cut", json!({"bytes": null})),
        ("whole", json!({"bytes": 5})),
    ] {
        let mut stream = TcpStream::connect(format!("127.0.0.1:{}", pool.port)).unwrap();
        let save =
            json!({"do": "save", "worker": pool.name(0), "job": 1, "attempt": 0, "bytes": 5});
        stream.write_all(format!("{save}\n").as_bytes()).unwrap();
        let mut input = BufReader::new(stream.try_clone().unwrap());
        input.read_line(&mut String::new()).unwrap();
        stream.write_all(sent.as_bytes()).unwrap();
        stream.shutdown(std::net::Shutdown::Write).unwrap();
        let _ = input.read_line(&mut String::new());
        assert_eq!(pool.send(&json!({"do": "load", "job": 1})), kept, "{sent}");
    }
}

#[test]
fn a_misspelt_message_is_refused_with_a_reason() {
    let pool = Pool::coordinator(&[], 1);
    let said = pool.send(&json!({"do": "cancel", "jbo": 1}));
    assert!(
        said["error"].to_string().contains("missing field `job`"),
        "{said}"
    );
}

#[test]
fn long_commands_run_and_one_that_is_too_long_is_refused() {
    let pool = Pool::with(json!({"cores": 3}));
    let word = "x".repeat(100_000);
    let long = |words: usize| {
        let mut args = vec!["--", "sh", "-c", "sleep 1"];
        args.extend(std::iter::repeat_n(word.as_str(), words));
        args
    };
    let jobs = [(); 3].map(|()| pool.submit(&long(4)));
    assert!(pool.run(&["status"]).0, "status cannot show them");
    for job in jobs {
        pool.wait_for(&job, "completed");
    }
    let mut refused = pool
        .command(&[&["submit"], &long(12)[..]].concat())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    std::thread::sleep(Duration::from_secs(1));
    let ended = refused.try_wait().unwrap();
    let _ = refused.kill();
    assert_eq!(ended.and_then(|e| e.code()), Some(125), "it asks for ever");
}

#[test]
fn a_worker_that_could_hang_past_its_lease_runs_nothing() {
    let mut pool = Pool::coordinator(&[json!({})], 30);
    pool.set("restart_after_silent_seconds", 3600.into());
    pool.worker(0);
    let job = pool.submit(&["--", "true"]);
    std::thread::sleep(Duration::from_secs(3));
    assert!(!pool.run(&["status", &job]).1.contains("completed"));
}

#[test]
fn a_missing_or_unknown_setting_is_refused_at_once() {
    let pool = Pool::coordinator(&[], 1);
    let path = pool.dir.join("settings.json");
    let whole: Value = serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
    let refusal = |settings: &Value| {
        std::fs::write(&path, settings.to_string()).unwrap();
        let out = pool.command(&["status"]).output().unwrap();
        String::from_utf8(out.stderr).unwrap()
    };
    let mut missing = whole.clone();
    missing.as_object_mut().unwrap().remove("kernel");
    assert!(refusal(&missing).contains("missing field `kernel`"));
    let mut misspelt = whole;
    misspelt["machines"]["main"] = json!({"core": 2});
    assert!(refusal(&misspelt).contains("unknown field `core`"));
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
    assert_eq!(code, 125, "a failed setup looks like a failed command");
    assert!(shown.contains("the setup script in t3.json failed") && !shown.contains("ran\n"));
    assert_eq!(
        pool.run_in(&folder, &["--no-such-option", "1", "--", "true"])
            .0,
        125
    );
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
    let script = "echo $CARIBOU_ATTEMPT | tee made; test $CARIBOU_ATTEMPT = 1 || kill -KILL $$";
    let (code, shown, said) = pool.run_in(&folder, &["--out", "made", "--", "sh", "-c", script]);
    assert_eq!((code, shown.as_str()), (0, "0\n1\n"), "{said}");
    assert!(said.contains("ended early (killed)"), "{said}");
    assert_eq!(std::fs::read_to_string(folder.join("made")).unwrap(), "1\n");
}

/// The job writes its step number, and waits until told to go on.
const STEPS: &str = "n=$(cat state/step 2>/dev/null || echo 0); echo began at $n; \
    if [ $n = 0 ]; then mkdir -p state; echo 7 > state/new; mv state/new state/step; sleep 60; fi; \
    cp state/step made";

#[test]
fn a_change_made_just_after_git_looked_is_sent() {
    let pool = Pool::start();
    let folder = pool.project();
    std::fs::write(folder.join("part/file"), "old").unwrap();
    git(&folder, &["add", "--all"]);
    std::fs::write(folder.join("part/file"), "new").unwrap();
    std::thread::sleep(Duration::from_millis(1100));
    let said = pool.run_in(&folder, &["--", "cat", "part/file"]).1;
    assert_eq!(said, "new");
}

#[test]
fn a_lost_job_continues_from_the_progress_it_saved() {
    let mut pool = Pool::coordinator(&[json!({}), json!({})], 30);
    pool.worker(0);
    let folder = pool.project();
    std::fs::write(folder.join(".gitignore"), "made\nstate\n").unwrap();
    let submit = |pool: &Pool| {
        let args = [
            "submit", "--resume", "state", "--out", "made", "--", "sh", "-c", STEPS,
        ];
        let out = pool.command(&args).current_dir(&folder).output().unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        text.trim().strip_prefix("job ").unwrap().to_string()
    };
    let job = submit(&pool);
    let says = |pool: &Pool, job: &str, what: &str| pool.run(&["status", job]).1.contains(what);
    pool.wait("a save", |p| says(p, &job, "progress saved"));

    pool.restart_with(json!({}));
    let old = pool.name(0);
    systemctl(&["stop", &format!("caribouworker-{old}.service")]);
    pool.worker(1);
    let join = |joins: &Value| {
        pool.send(&json!({"do": "join", "worker": old, "joins": joins,
        "mode": "ownerBusy", "capacity": {"cores": 1, "ram_mb": 100, "local": 1}}))
    };
    let joins = join(&json!(0))["joins"].clone();
    join(&joins);

    let mut late = TcpStream::connect(format!("127.0.0.1:{}", pool.port)).unwrap();
    let request = json!({"do": "save", "worker": old, "job": job.parse::<u64>().unwrap(),
        "attempt": 0, "bytes": 4});
    late.write_all(format!("{request}\nlate").as_bytes())
        .unwrap();
    let mut answer = String::new();
    std::io::Read::read_to_string(&mut late, &mut answer).unwrap();
    assert!(answer.contains(r#""saved":false"#), "{answer}");

    let end = pool.wait_for(&job, "completed");
    assert!(end.contains("began at 7"), "{end}");
    assert!(!end.contains("run_ms"), "{end}");
    let left = || {
        std::fs::read_dir(pool.dir.join("data/job-output"))
            .unwrap()
            .flatten()
    };
    assert!(left().all(|f| f.path().extension().unwrap() == "log"));

    let next = submit(&pool);
    pool.wait("a fresh start", |p| says(p, &next, "began at 0"));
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
    let script = "test $CARIBOU_ATTEMPT = 1 || kill -KILL $$
        exec python3 -c 'import time; x = b\"1\" * (40 << 20); time.sleep(1)'";
    let job = pool.submit(&["--", "sh", "-c", script]);
    pool.wait_for(&job, "completed");
    let db = pool.db();
    let mut query = db
        .prepare("SELECT how, exit, run_ms, peak_mb, cpu_ms, busy_percent, name FROM attempts JOIN nodes ON id = machine")
        .unwrap();
    type Row = (String, Option<i64>, i64, i64, i64, i64, String);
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
    assert!(killed.0 == "killed" && killed.1.is_none(), "{rows:?}");
    assert!(
        completed.0 == "completed" && completed.1 == Some(0),
        "{rows:?}"
    );
    assert!((1000..3000).contains(&completed.2), "{rows:?}");
    assert!((40..64).contains(&completed.3), "{rows:?}");
    assert!(completed.4 > 0 && completed.5 <= 100, "{rows:?}");
    assert_eq!(completed.6, pool.name(0));
    let shown: Value = serde_json::from_str(&pool.run(&["status", &job, "--json"]).1).unwrap();
    assert_eq!(shown["jobs"][0]["peak_mb"], completed.3);
}

#[test]
fn an_attempt_that_cannot_start_does_not_end_the_worker() {
    let pool = Pool::with(json!({"cores": 2}));
    let mark = pool.dir.join("ran");
    let script = format!("echo >> {}; sleep 3", mark.display());
    let running = pool.submit(&["--", "sh", "-c", &script]);
    pool.wait("start", |_| lines(&mark) == 1);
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
    pool.set("keep_unused_copies_days", 0.into());
    pool.set("keep_results_days", 0.into());
    pool.worker(0);
    let folder = pool.project();
    assert_eq!(pool.run_in(&folder, &["--", "touch", "cache"]).0, 0);
    assert_eq!(
        pool.run_in(&folder, &["--", "test", "!", "-e", "cache"]).0,
        0
    );
    std::thread::sleep(Duration::from_secs(1));
    pool.restart_with(json!({}));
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
    let mut pool = Pool::coordinator(&[], 1);
    pool.restart_with(json!({"disk_reserve_mb": 1000}));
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
    assert!(pool.run(&["cancel", &first]).0);
    assert!(pool.run(&["cancel", &second]).0);
    assert!(pool.run(&["forget", &name]).0);
    assert!(state(&third).contains(&format!("waiting for {name}, which is not in the pool")));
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
    let script = "trap '' TERM; test $CARIBOU_ATTEMPT != 0 || sleep 600";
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
    let joins = |p: &Pool| -> i64 {
        p.db()
            .query_row("SELECT joins FROM nodes", [], |r| r.get(0))
            .unwrap()
    };
    let before = joins(&pool);
    pool.signal_worker(0, "KILL");
    pool.wait("restart", |p| joins(p) > before);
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

/// Submits a job, says which machine it went to, and finishes it with these measurements.
fn finish_one(pool: &Pool, args: &[&str], measured: impl Fn(usize) -> Value) -> usize {
    let job = pool.submit(args);
    let status = pool.run(&["status", &job]).1;
    let first = status.lines().next().unwrap();
    let worker = (0..3)
        .find(|w| first.contains(&pool.name(*w)))
        .expect(first);
    let mut report = measured(worker);
    report["do"] = "complete".into();
    report["worker"] = pool.name(worker).into();
    report["job"] = job.parse::<u64>().unwrap().into();
    report["attempt"] = 0.into();
    pool.send(&report);
    worker
}

#[test]
fn a_command_goes_where_it_finished_soonest_before() {
    let pool = Pool::coordinator(&[], 1);
    let size = json!({"cores": 4, "ram_mb": 8000, "local": 4});
    let busy = |amounts: [u32; 3]| {
        for (worker, amount) in amounts.into_iter().enumerate() {
            let name = pool.name(worker);
            pool.send(&json!({"do": "renew", "worker": name, "running": [], "load": load(amount, 8000, 9000)}));
        }
    };
    for worker in 0..3 {
        pretend_machine(&pool, worker, size.clone(), Value::Null);
    }
    let run = |command: &str, times: [u32; 3]| {
        let took = |worker: usize| json!({"exit": 0, "run_ms": times[worker]});
        finish_one(&pool, &["--", command], took)
    };
    let slow_first = [10000, 9000, 4000];
    busy([0, 40, 80]);
    assert_eq!(run("build", slow_first), 0, "no history: the least busy");
    busy([40, 0, 80]);
    assert_eq!(run("build", slow_first), 1);
    busy([80, 40, 0]);
    assert_eq!(run("build", slow_first), 2);
    busy([0, 40, 80]);
    assert_eq!(run("build", slow_first), 2, "less than half the time");
    assert_eq!(
        run("other", slow_first),
        0,
        "another command has its own history"
    );
    busy([0, 40, 80]);
    pool.submit(&["--on", &pool.name(2), "--cores", "4", "--", "sleep"]);
    assert_eq!(run("build", slow_first), 1, "the faster of the two left");
    busy([0, 0, 80]);
    let first = finish_one(&pool, &["--", "new"], |_| json!({"exit": 1, "run_ms": 10}));
    let finishes = || {
        finish_one(
            &pool,
            &["--", "new"],
            |_| json!({"exit": 0, "run_ms": 5000}),
        )
    };
    assert_ne!(finishes(), first, "an idle machine was never tried");
    assert_ne!(
        finishes(),
        first,
        "a quick failure looked like a quick machine"
    );
}

#[test]
fn a_job_waits_for_a_faster_machine_that_is_nearly_free() {
    let pool = Pool::coordinator(&[], 60);
    let size = json!({"cores": 1, "ram_mb": 8000, "local": 1});
    for worker in 0..2 {
        pretend_machine(&pool, worker, size.clone(), Value::Null);
    }
    let name = |worker: usize| pool.name(worker);
    let times = [[60_000, 600_000], [30_000, 30_000]];
    for (command, times) in ["build", "short"].iter().zip(times) {
        for (worker, ms) in times.into_iter().enumerate() {
            let took = |_| json!({"exit": 0, "run_ms": ms});
            finish_one(&pool, &["--on", &name(worker), "--", command], took);
        }
    }
    let state = |job: &str| pool.run(&["status", job]).1;
    let ahead = pool.submit(&["--on", &name(0), "--", "short"]);
    let build = pool.submit(&["--", "build"]);
    let shown = state(&build);
    assert!(
        shown.contains(&format!("waiting for {}", name(0))),
        "{shown}"
    );
    let short = pool.submit(&["--", "short"]);
    assert!(state(&short).contains(&format!("placed on {}", name(1))));
    let ahead: u64 = ahead.parse().unwrap();
    pool.send(
        &json!({"do": "complete", "worker": name(0), "job": ahead, "attempt": 0, "exit": 0,
        "run_ms": 30_000}),
    );
    assert!(state(&build).contains(&format!("placed on {}", name(0))));
}

#[test]
fn a_job_stops_waiting_when_the_faster_machine_is_not_freed() {
    let mut pool = Pool::coordinator(&[], 60);
    pool.restart_with(json!({"keep_machine_clear_after_minutes": 60}));
    let size = json!({"cores": 1, "ram_mb": 8000, "local": 1});
    for worker in 0..2 {
        pretend_machine(&pool, worker, size.clone(), Value::Null);
        let ms = [10_000, 60_000][worker];
        let took = |_| json!({"exit": 0, "run_ms": ms});
        finish_one(&pool, &["--on", &pool.name(worker), "--", "build"], took);
    }
    let first = pool.submit(&["--on", &pool.name(0), "--", "build"]);
    let build = pool.submit(&["--", "build"]);
    let state = || pool.run(&["status", &build]).1;
    assert!(state().contains("should finish it sooner"), "{}", state());
    let moved = format!("placed on {}", pool.name(1));
    pool.wait("the free machine", |pool| {
        for (worker, job) in [(0, &first), (1, &build)] {
            let running = json!([[job.parse::<u64>().unwrap(), 0]]);
            pool.send(&json!({"do": "renew", "worker": pool.name(worker), "running": running}));
        }
        state().contains(&moved)
    });
}

#[test]
fn a_repeated_command_books_what_it_used() {
    let pool = Pool::coordinator(&[], 1);
    let size = json!({"cores": 4, "ram_mb": 1000, "local": 4});
    pretend_machine(&pool, 0, size, Value::Null);
    let booked = |args: &[&str], measured: Value| {
        let job = pool.submit(args);
        let name = pool.name(0);
        let reply = pool.send(&json!({"do": "renew", "worker": name, "running": []}));
        let booked = reply["jobs"][0]["booked"].clone();
        let mut report = measured;
        report["do"] = "complete".into();
        report["worker"] = name.into();
        report["job"] = job.parse::<u64>().unwrap().into();
        report["attempt"] = 0.into();
        pool.send(&report);
        (
            booked["cores"].as_u64().unwrap(),
            booked["ram_mb"].as_u64().unwrap(),
        )
    };
    let used =
        |peak: u32, cpu: u32| json!({"exit": 0, "run_ms": 1000, "peak_mb": peak, "cpu_ms": cpu});
    assert_eq!(
        booked(&["--", "a"], used(200, 2500)),
        (1, 64),
        "the default"
    );
    assert_eq!(
        booked(&["--", "a"], used(10, 100)),
        (3, 260),
        "the peak and 30% more"
    );
    assert_eq!(
        booked(&["--ram-mb", "50", "--", "a"], used(10, 100)),
        (3, 50),
        "what was asked"
    );
    assert_eq!(
        booked(&["--", "b"], used(900, 9000)),
        (1, 64),
        "another command"
    );
    assert_eq!(
        booked(&["--", "b"], used(10, 100)),
        (4, 1000),
        "no more than a machine has"
    );
    for _ in 0..4 {
        booked(&["--", "a"], used(10, 100));
    }
    assert_eq!(
        booked(&["--", "a"], used(10, 100)),
        (1, 64),
        "old runs no longer count"
    );
}

#[test]
fn the_coordinator_comes_back_by_itself_even_with_a_broken_database() {
    let mut pool = Pool::start();
    let script = format!(
        "until test -e {}/go; do sleep 0.05; done",
        pool.dir.display()
    );
    let kept = pool.submit(&["--", "true"]);
    pool.wait_for(&kept, "completed");
    let job = pool.submit(&["--", "sh", "-c", &script]);
    pool.wait("start", |p| p.units().contains("running"));
    pool.kill_coordinator();
    assert!(pool.run(&["coordinator"]).0);
    assert!(!pool.run(&["coordinator"]).0, "it started twice");
    let restarts = |count: &str| {
        let shown = systemctl(&["show", "--property=NRestarts", "--value", &pool.service()]);
        shown.trim() == count && pool.run(&["status"]).0
    };
    for (count, signal) in [("1", "KILL"), ("2", "STOP")] {
        systemctl(&["kill", &format!("--signal={signal}"), &pool.service()]);
        pool.wait(signal, |_| restarts(count));
    }
    std::fs::write(pool.dir.join("go"), "").unwrap();
    pool.wait_for(&job, "completed");
    assert!(pool.run(&["status", &job]).1.contains("attempt: 0"));

    pool.wait("a backup", |p| {
        let saved = rusqlite::Connection::open(p.dir.join("data/caribou-backup.db")).unwrap();
        let jobs = saved.query_row("SELECT count(*) FROM jobs", [], |r| r.get(0));
        jobs == Ok(2)
    });
    std::fs::write(pool.dir.join("data/caribou.db"), "not a database").unwrap();
    let _ = std::fs::remove_file(pool.dir.join("data/caribou.db-wal"));
    systemctl(&["kill", "--signal=KILL", &pool.service()]);
    pool.wait("a new database", |_| restarts("3"));
    assert!(pool.run(&["status"]).1.contains("the database broke"));
    pool.wait("worker", |p| p.is_up(0));
    let state = |job: &str| pool.run(&["status", job]).1;
    assert!(state(&kept).contains("completed"));
    assert!(
        state(&job).contains("lost with the database"),
        "it may run twice"
    );
    let next = pool.submit(&["--", "true"]);
    assert_eq!(next, "3");
    pool.wait_for(&next, "completed");
    std::thread::sleep(Duration::from_secs(3));
    assert!(restarts("3"), "a healthy coordinator was restarted");

    systemctl(&["stop", &pool.service()]);
    pool.db().pragma_update(None, "user_version", 7).unwrap();
    let out = pool.command(&["coordinator", "here"]).output().unwrap();
    let said = String::from_utf8(out.stderr).unwrap();
    assert!(said.contains("another version"), "{said}");

    std::fs::remove_file(pool.dir.join("data/caribou.db")).unwrap();
    std::fs::write(pool.dir.join("data/caribou-backup.db"), "not a database").unwrap();
    pool.restart_coordinator();
    pool.wait("an empty database", |p| p.run(&["status"]).0);
    assert_eq!(pool.count("true"), 0);
}

#[test]
fn nothing_is_lost_while_the_coordinators_disk_is_nearly_full() {
    let mut pool = Pool::start();
    let folder = pool.project();
    let go = pool.dir.join("go");
    let script = format!(
        "echo first; until test -e {}-$CARIBOU_JOB; do sleep 0.05; done; echo last",
        go.display()
    );
    let plain = pool.submit(&["--", "sh", "-c", &script]);
    submit_with_code(&pool, &folder, &format!("{script}; echo result > made"));
    for job in ["1", "2"] {
        pool.wait("first", |p| {
            p.run(&["status", job]).1.contains("tail: first")
        });
    }
    let mut reserve = |amount: u32| {
        pool.restart_with(json!({"disk_reserve_mb": amount}));
    };
    reserve(u32::MAX);
    for job in ["1", "2"] {
        std::fs::write(format!("{}-{job}", go.display()), "").unwrap();
        std::thread::sleep(Duration::from_secs(3));
    }
    reserve(0);
    for job in [plain.as_str(), "2"] {
        let mut attach = pool.command(&["attach", job]);
        let out = attach.current_dir(&folder).output().unwrap();
        let printed = String::from_utf8(out.stdout).unwrap();
        assert!(
            out.status.success() && printed.starts_with("first\nlast\n"),
            "{printed}"
        );
        assert!(pool.run(&["status", job]).1.contains("attempt: 0"));
    }
    let made = std::fs::read_to_string(folder.join("made")).unwrap();
    assert_eq!(made, "result\n");
}

/// Answers as Tailscale does, from files.
const TAILSCALE: &str = r#"#!/bin/sh
case $1 in status) cat DIR/self;; whois) cat DIR/caller;; esac"#;

#[test]
fn results_say_what_was_there_before_the_command() {
    let pool = Pool::start();
    let folder = pool.project();
    let run = |script| pool.run_in(&folder, &["--out", "made", "--", "sh", "-c", script]);
    let (code, shown, _) = run("mkdir made; echo > made/a");
    assert_eq!((code, shown.as_str()), (0, ""));
    let (code, shown, _) = run("echo > made/b; touch -d 2001-01-01 made/b");
    assert!(
        code == 0 && shown.contains("1 of 2 files were there before"),
        "{shown}"
    );
}

#[test]
fn only_the_owners_devices_are_answered_and_each_for_itself() {
    let mut pool = Pool::coordinator(&[json!({})], 30);
    let probe = std::net::UdpSocket::bind("0.0.0.0:0").unwrap();
    probe.connect("192.0.2.1:9").unwrap();
    let address = probe.local_addr().unwrap().ip().to_string();
    let tool = pool.dir.join("tailscale");
    let script = TAILSCALE.replace("DIR", &pool.dir.display().to_string());
    std::fs::write(&tool, script).unwrap();
    std::fs::set_permissions(&tool, PermissionsExt::from_mode(0o755)).unwrap();
    let (dir, name) = (pool.dir.clone(), pool.name(0));
    let caller = |machine: Value| {
        let node = json!({"Node": machine}).to_string();
        std::fs::write(dir.join("new"), node).unwrap();
        std::fs::rename(dir.join("new"), dir.join("caller")).unwrap();
    };
    let own = json!({"Name": format!("{}-{}.example.ts.net.", &name[..2], &name[2..]), "User": 7});
    let this = json!({"Self": {"TailscaleIPs": [address], "UserID": 7}});
    std::fs::write(dir.join("self"), this.to_string()).unwrap();
    caller(own.clone());

    pool.kill_coordinator();
    pool.set("listen", format!("{address}:{}", pool.port).into());
    let path = format!("{}:{}", dir.display(), std::env::var("PATH").unwrap());
    let start = |pool: &Pool| {
        let mut command = pool.command(&["coordinator", "here"]);
        command.env("PATH", &path).stdout(Stdio::null());
        command.spawn().unwrap()
    };
    pool.children[0] = start(&pool);
    pool.wait("coordinator", |p| p.run(&["status"]).0);
    pool.worker(0);
    let folder = pool.project();
    assert_eq!(pool.run_in(&folder, &["--", "cat", "part/file"]).1, "new\n");

    let said = |args: &[&str]| {
        let out = pool.command(args).output().unwrap();
        String::from_utf8(out.stderr).unwrap()
    };
    for (key, value) in [
        ("User", json!(8)),
        ("Tags", json!(["tag:x"])),
        ("Sharer", json!(8)),
    ] {
        let mut other = own.clone();
        other[key] = value;
        caller(other);
        assert!(
            said(&["status"]).contains("not one of the owner's"),
            "{key}"
        );
        let (code, ..) = pool.run_in(&folder, &["--", "true"]);
        assert_eq!(code, 125, "{key}");
    }
    let mut elsewhere = own.clone();
    elsewhere["Name"] = "other.example.ts.net.".into();
    caller(elsewhere);
    assert!(pool.run(&["status"]).0);
    pool.wait("silence", |p| !p.is_up(0));

    std::fs::remove_file(dir.join("caller")).unwrap();
    let mut waiting = pool.command(&["run", "--", "true"]).spawn().unwrap();
    std::thread::sleep(Duration::from_millis(500));
    caller(own);
    assert!(
        waiting.wait().unwrap().success(),
        "a silent Tailscale was a refusal"
    );

    let this = json!({"Self": {"TailscaleIPs": ["100.64.0.1"], "UserID": 7}});
    std::fs::write(dir.join("self"), this.to_string()).unwrap();
    pool.kill_coordinator();
    pool.children[0] = start(&pool);
    assert!(
        !pool.children[0].wait().unwrap().success(),
        "it listens to everyone"
    );
}

#[test]
fn a_report_about_another_machines_job_is_ignored() {
    let pool = Pool::coordinator(&[], 1);
    let size = json!({"cores": 4, "ram_mb": 8000, "local": 4});
    pretend_machine(&pool, 0, size.clone(), Value::Null);
    pretend_machine(&pool, 1, size, Value::Null);
    let job = pool.submit(&["--on", &pool.name(0), "--", "true"]);
    let send = |what: &str, worker: usize| {
        pool.send(
            &json!({"do": what, "worker": pool.name(worker), "job": 1, "attempt": 0,
            "exit": 0, "at": 0, "text": format!("from {worker}")}),
        );
        pool.run(&["status", &job]).1
    };
    assert!(!send("output", 1).contains("from 1"));
    assert!(send("complete", 1).contains("placed on"));
    assert!(send("output", 0).contains("from 0"));
    assert!(send("complete", 0).contains("completed"));
}

#[test]
fn a_new_database_can_reuse_job_numbers() {
    let mut pool = Pool::with(json!({"cores": 2}));
    let ended = pool.submit(&["--", "echo", "from the lost database"]);
    pool.wait_for(&ended, "completed");
    let running = pool.submit(&["--", "sh", "-c", "while :; do echo old; sleep 0.02; done"]);
    pool.wait("old output", |p| {
        p.run(&["status", &running]).1.contains("tail: old\nold")
    });
    pool.lose_database();
    for old in [ended, running] {
        let new = pool.submit(&["--", "echo", "new"]);
        assert_eq!(old, new);
        pool.wait_for(&new, "completed");
        let saved = pool.dir.join(format!("data/job-output/{new}-0.log"));
        assert_eq!(std::fs::read_to_string(saved).unwrap(), "new\n");
    }
}

#[test]
fn a_silent_machine_loses_its_job_when_its_lease_ends() {
    let pool = Pool::coordinator(&[], 1000);
    let size = json!({"cores": 4, "ram_mb": 8000, "local": 4});
    pretend_machine(&pool, 0, size, Value::Null);
    let begun = Instant::now();
    let job = pool.submit(&["--", "true"]);
    assert!(pool.run(&["status", &job]).1.contains("placed on"));
    let name = pool.name(0);
    assert!(!pool.run(&["forget", &name]).0, "it has a job");
    pool.wait_for(&job, "waiting");
    let took = begun.elapsed();
    assert!(
        took > Duration::from_millis(1900),
        "taken back after {took:?}"
    );
    assert!(pool.run(&["status"]).1.contains("suspect"));
    assert!(pool.run(&["forget", &name]).0);
    assert!(!pool.run(&["forget", &name]).0, "it is gone");
    let renew = json!({"do": "renew", "worker": name, "running": []});
    assert_eq!(pool.send(&renew)["join"], true);
}

#[test]
fn the_kernel_is_told_whose_turn_it_is_and_who_is_overdue() {
    let pool = Pool::coordinator(&[], 60);
    let size = json!({"cores": 1, "ram_mb": 8000, "local": 1});
    pretend_machine(&pool, 0, size, Value::Null);
    pool.submit_from("a", &["--", "true"]);
    let closed = pool.submit_from("b", &["--", "true"]);
    assert!(pool.run(&["cancel", &closed]).0);
    pool.submit_from("b", &["--", "true"]);
    let told = || -> Value {
        pool.submit_from("a", &["--", "true"]);
        pool.run(&["cancel", "1"]);
        let last = "SELECT event FROM events WHERE json_extract(event, '$.type') = 'fill' ORDER BY id DESC";
        let text: String = pool.db().query_row(last, [], |r| r.get(0)).unwrap();
        serde_json::from_str::<Value>(&text).unwrap()["facts"].take()
    };
    std::thread::sleep(Duration::from_millis(2100));
    pool.send(&json!({"do": "renew", "worker": pool.name(0), "running": [[1, 0]]}));
    let facts = told();
    let [b, a] = facts["asks"].as_array().unwrap().as_slice() else {
        panic!("{facts}")
    };
    assert!(
        b["job"] == 3 && a["job"] == 4 && b["who"] != a["who"],
        "{facts}"
    );
    assert!(
        b["since"].as_u64() > Some(0) && a["since"].as_u64() > b["since"].as_u64(),
        "{facts}"
    );
    let due = |ask: &Value| ask["submitted"].as_u64().unwrap() + 120_000;
    assert_eq!(facts["patience"], 120_000);
    let now = facts["now"].as_u64().unwrap();
    assert!(due(b) <= now && now < due(a), "{facts}");
}

#[test]
fn a_job_that_failed_on_one_machine_goes_to_another() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.restart_with(json!({"first_retry_after_seconds": 0}));
    let size = json!({"cores": 4, "ram_mb": 8000, "local": 4});
    pretend_machine(&pool, 0, size.clone(), load(0, 8000, 90000));
    pretend_machine(&pool, 1, size, load(90, 8000, 90000));
    let state = |job: &str| pool.run(&["status", job]).1;
    let jobs: Vec<String> = (0..3).map(|_| pool.submit(&["--", "true"])).collect();
    for job in &jobs {
        assert!(state(job).contains(&format!("placed on {}", pool.name(0))));
    }
    for job in &jobs {
        let number: u64 = job.parse().unwrap();
        pool.send(
            &json!({"do": "fail", "worker": pool.name(0), "job": number, "attempt": 0,
            "why": "could not start"}),
        );
        assert!(state(job).contains(&format!("placed on {}", pool.name(1))));
    }
    assert!(pool.run(&["status"]).1.contains("avoided"));
    let new = pool.submit(&["--", "true"]);
    assert!(state(&new).contains(&format!("placed on {}", pool.name(1))));
}

#[test]
fn code_that_went_wrong_on_one_machine_is_tried_on_another() {
    let pool = Pool::coordinator(&[], 1);
    let size = json!({"cores": 4, "ram_mb": 8000, "local": 4});
    pretend_machine(&pool, 0, size.clone(), load(0, 8000, 90000));
    pretend_machine(&pool, 1, size, load(90, 8000, 90000));
    let next = AtomicU32::new(0);
    let run = |tree: &str, exit: u32| {
        let key = next.fetch_add(1, Ordering::Relaxed).to_string();
        let job = pool.send(
            &json!({"do": "submit", "command": ["test"], "submitter": "a", "project": "p",
            "request": key, "needs": {}, "source": {"tree": tree, "commit": "", "top": "", "folder": "",
                "out": [], "resume": []}}),
        )["job"]
            .clone();
        let status = pool.run(&["status", &job.to_string()]).1;
        let worker = (0..2)
            .find(|w| status.contains(&pool.name(*w)))
            .expect(&status);
        pool.send(
            &json!({"do": "complete", "worker": pool.name(worker), "job": job,
            "attempt": 0, "exit": exit}),
        );
        worker
    };
    for tree in ["a", "b", "c"] {
        assert_eq!(run(tree, 1), 0);
        assert!(!pool.run(&["status"]).1.contains("avoided"));
        assert_eq!(
            run(tree, 0),
            1,
            "the same code went back to where it failed"
        );
    }
    assert!(pool.run(&["status"]).1.contains("avoided"));
    assert_eq!(run("d", 0), 1, "a machine that breaks commands was used");
}

#[test]
fn an_unwell_machine_is_blamed_for_an_error() {
    let pool = Pool::coordinator(&[json!({"vram_mb": 100})], 30);
    let tool = pool.dir.join("nvidia-smi");
    std::fs::write(&tool, "#!/bin/sh\nexit 9\n").unwrap();
    std::fs::set_permissions(&tool, PermissionsExt::from_mode(0o755)).unwrap();
    let path = format!("{}:{}", pool.dir.display(), std::env::var("PATH").unwrap());
    let mut start = pool.command(&["worker", &pool.name(0)]);
    assert!(start.env("PATH", path).status().unwrap().success());
    pool.wait("worker", |p| p.is_up(0));
    let how = |args: &[&str]| {
        let job = pool.submit(args);
        pool.wait("the end of an attempt", |p| {
            p.run(&["status", &job]).1.contains("last_attempt")
        });
        pool.run(&["status", &job]).1
    };
    assert!(how(&["--", "false"]).contains("last_attempt: failed"));
    let shown = how(&["--vram-mb", "10", "--", "false"]);
    assert!(
        shown.contains("GPU does not answer") && shown.contains("fails: 1"),
        "{shown}"
    );
    pool.set("disk_reserve_mb", u32::MAX.into());
    let shown = how(&["--", "false"]);
    assert!(shown.contains("disk is nearly full"), "{shown}");
}

#[test]
fn a_job_lost_with_its_machine_too_often_is_given_up() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.restart_with(json!({"first_retry_after_seconds": 0, "give_up_after_lost_machines": 2}));
    let join = |joins: u32, mode: &str| {
        pool.send(
            &json!({"do": "join", "joins": joins, "worker": pool.name(0), "mode": mode,
            "capacity": {"cores": 4, "ram_mb": 8000, "local": 4}}),
        )
    };
    join(0, "up");
    let job = pool.submit(&["--", "true"]);
    let mut joins = 1;
    for (mode, expected) in [
        ("ownerBusy", "waiting"),
        ("up", "placed on"),
        ("ownerBusy", "waiting"),
        ("up", "placed on"),
        ("up", "placed on"),
        ("up", "gave up"),
    ] {
        join(joins, mode);
        joins += 1;
        let shown = pool.run(&["status", &job]).1;
        assert!(shown.contains(expected), "{joins} {mode}: {shown}");
    }
}

/// Stands between the coordinator and the kernel, to refuse to fill or to hang once.
const BAD_KERNEL: &str = r#"#!/bin/sh
while read -r line; do
    if [ -e DIR/hang ]; then rm DIR/hang; exec sleep 600; fi
    case "$line" in *'"type":"fill"'*)
        if [ -e DIR/refuse ]; then echo '{"error":"broken on purpose"}'; continue; fi;;
    esac
    printf '%s\n' "$line" | KERNEL
done"#;

#[test]
fn a_kernel_that_hangs_or_refuses_does_not_stop_running_jobs() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.kill_coordinator();
    let path = pool.dir.join("bad-kernel");
    let text = BAD_KERNEL.replace("DIR", pool.dir.to_str().unwrap());
    std::fs::write(&path, text.replace("KERNEL", KERNEL)).unwrap();
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    pool.set("kernel", path.to_str().unwrap().into());
    pool.restart_coordinator();
    pool.wait("coordinator", |p| p.run(&["status"]).0);
    let size = json!({"cores": 4, "ram_mb": 8000, "local": 4});
    pretend_machine(&pool, 0, size, load(0, 8000, 90000));
    pool.submit(&["--", "true"]);
    let beat = || pool.send(&json!({"do": "renew", "worker": pool.name(0), "running": [[1, 0]]}));
    std::fs::write(pool.dir.join("refuse"), "").unwrap();
    assert_eq!(beat()["jobs"][0]["job"], 1);
    let waiting = pool.submit(&["--", "true"]);
    let shown = pool.run(&["status"]).1;
    assert!(
        shown.contains("cannot be placed: kernel: broken on purpose"),
        "{shown}"
    );
    std::fs::remove_file(pool.dir.join("refuse")).unwrap();
    std::fs::write(pool.dir.join("hang"), "").unwrap();
    assert_eq!(beat()["jobs"].as_array().unwrap().len(), 2);
    let shown = pool.run(&["status", &waiting]).1;
    assert!(
        shown.contains("placed on") && !shown.contains("cannot be placed"),
        "{shown}"
    );
}

/// A coordinator that does exactly what each test needs, so that one worker rule can be checked alone.
struct Script {
    pool: Pool,
    listener: TcpListener,
    mark: PathBuf,
}

const LEASE: Duration = Duration::from_millis(2500);

impl Script {
    fn start() -> Script {
        let mut pool = Pool::coordinator(&[json!({})], 1);
        pool.kill_coordinator();
        let listener = TcpListener::bind(format!("127.0.0.1:{}", pool.port)).unwrap();
        assert!(pool.run(&["worker", &pool.name(0)]).0);
        let mark = pool.dir.join("ran");
        let script = Script {
            pool,
            listener,
            mark,
        };
        let config = json!({"workerLease": LEASE.as_millis() as u64, "coordinatorLease": 1000000,
            "stopTime": 1000, "heartbeat": 300, "kinds": []});
        script.answer("join", |_| json!({"config": config}));
        script
    }
    fn next_request(&self) -> (TcpStream, Value) {
        let begun = Instant::now();
        self.listener.set_nonblocking(true).unwrap();
        loop {
            if let Ok((stream, _)) = self.listener.accept() {
                stream.set_nonblocking(false).unwrap();
                let mut line = String::new();
                BufReader::new(&stream).read_line(&mut line).unwrap();
                return (stream, serde_json::from_str(&line).unwrap());
            }
            assert!(begun.elapsed() < Duration::from_secs(10), "nothing asked");
            std::thread::sleep(Duration::from_millis(5));
        }
    }
    /// Waits for one kind of request and answers it, or hangs up on null. Others are answered as if nothing happened.
    fn answer(&self, kind: &str, reply: impl Fn(&Value) -> Value) -> Value {
        for _ in 0..200 {
            let (mut stream, request) = self.next_request();
            let answer = match request["do"].as_str().unwrap() {
                asked if asked == kind => reply(&request),
                "news" => continue,
                _ => json!({"accepted": true}),
            };
            if !answer.is_null() {
                let _ = stream.write_all(format!("{answer}\n").as_bytes());
            }
            if request["do"] == kind {
                return request;
            }
        }
        panic!("the worker never sent {kind}");
    }
    fn job(&self, script: &str) -> Value {
        let script = format!("echo $CARIBOU_ATTEMPT >> {}; {script}", self.mark.display());
        json!({"jobs": [{"job": 1, "attempt": 0, "command": ["sh", "-c", script], "project": "p",
            "source": null, "booked": {"cores": 1, "ram_mb": 64}}]})
    }
    fn wait_for_start(&self) {
        self.pool.wait("start", |_| self.mark.exists());
    }
    fn running(&self) -> bool {
        self.pool.units().contains(".scope")
    }
}

#[test]
fn a_worker_starts_only_what_an_answered_heartbeat_listed() {
    let script = Script::start();
    let job = script.job("sleep 600");
    script.answer("renew", |_| job.clone());
    let second = script.answer("renew", |_| {
        std::thread::sleep(Duration::from_millis(500));
        assert!(!script.running(), "started before it was listed");
        job.clone()
    });
    assert_eq!(second["running"], json!([[1, 0]]));
    script.wait_for_start();
    let worker = format!("caribouworker-{}.service", script.pool.name(0));
    systemctl(&["kill", "--signal=STOP", &worker]);
    systemctl(&["stop", &worker]);
    assert!(!script.running(), "a job outlived its worker");
}

#[test]
fn a_worker_times_its_lease_from_when_it_asked() {
    let script = Script::start();
    let job = script.job("sleep 600");
    script.answer("renew", |_| job.clone());
    script.answer("renew", |_| job.clone());
    script.wait_for_start();
    let asked = std::cell::Cell::new(Instant::now());
    script.answer("renew", |_| {
        asked.set(Instant::now());
        std::thread::sleep(Duration::from_millis(1500));
        job.clone()
    });
    let Script { pool, listener, .. } = script;
    drop(listener);
    pool.wait("stop", |p| !p.units().contains(".scope"));
    let took = asked.get().elapsed();
    let allowed = LEASE - Duration::from_millis(500)..LEASE + Duration::from_millis(900);
    assert!(allowed.contains(&took), "{took:?}");
}

#[test]
fn a_silent_coordinator_delays_a_stop_by_one_request_at_most() {
    let script = Script::start();
    let mut jobs = script.job("while :; do echo x; sleep 0.05; done");
    let mut second = jobs["jobs"][0].clone();
    second["job"] = 2.into();
    jobs["jobs"].as_array_mut().unwrap().push(second);
    script.answer("renew", |_| jobs.clone());
    script.answer("renew", |_| jobs.clone());
    script.pool.wait("start", |_| {
        script.mark.exists() && lines(&script.mark) == 2
    });
    script.answer("renew", |_| jobs.clone());
    let silent = Instant::now();
    script.pool.wait("stop", |_| !script.running());
    let took = silent.elapsed();
    assert!(took < Duration::from_secs(7), "{took:?}");
}

#[test]
fn a_worker_never_repeats_an_attempt_and_reports_until_it_is_heard() {
    let script = Script::start();
    let job = script.job("true");
    script.answer("renew", |_| job.clone());
    script.answer("renew", |_| job.clone());
    let unheard = script.answer("complete", |_| Value::Null);
    let first = script.answer("complete", |_| json!({"accepted": true}));
    assert_eq!(unheard, first);
    for _ in 0..4 {
        let beat = script.answer("renew", |_| job.clone());
        assert_eq!(beat["running"], json!([]));
    }
    assert_eq!(lines(&script.mark), 1);
}

#[test]
fn a_refused_report_does_not_stop_heartbeats() {
    let script = Script::start();
    let mut jobs = script.job("true");
    let mut second = script.job("sleep 600")["jobs"][0].clone();
    second["job"] = 2.into();
    jobs["jobs"].as_array_mut().unwrap().push(second);
    script.answer("renew", |_| jobs.clone());
    script.answer("renew", |_| jobs.clone());
    for _ in 0..3 {
        let report = script.answer("complete", |_| json!({"error": "broken on purpose"}));
        assert_eq!(report["job"], 1);
        let beat = script.answer("renew", |_| jobs.clone());
        assert_eq!(beat["running"], json!([[2, 0]]));
    }
    assert!(script.running());
}
