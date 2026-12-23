use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::net::{TcpListener, TcpStream};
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
    let deliver = |request: &str| {
        let mut far = TcpStream::connect(format!("127.0.0.1:{port}")).ok()?;
        far.write_all(request.as_bytes()).ok()?;
        let mut reply = String::new();
        BufReader::new(far).read_line(&mut reply).ok()?;
        Some(reply)
    };
    let mut request = String::new();
    BufReader::new(near.try_clone().ok()?)
        .read_line(&mut request)
        .ok()?;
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
            "hold_after_minutes": 2, "ram_reserve_mb": 0, "machines": machines, "suspect_after_heartbeats": 4, "worker_hang_seconds": 80,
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
    fn send(&self, message: &Value) {
        let mut stream = TcpStream::connect(format!("127.0.0.1:{}", self.port)).unwrap();
        stream.write_all(format!("{message}\n").as_bytes()).unwrap();
        let mut answer = String::new();
        BufReader::new(stream).read_line(&mut answer).unwrap();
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

/// Records each start, and any moment two copies of a job overlap. Every fourth job is killed once.
fn tracked_script(pool: &Pool, seconds: f32) -> String {
    let dir = pool.dir.display().to_string();
    format!(
        "exec 9> {dir}/lock-$POOL_JOB; flock -n 9 || echo >> {dir}/overlap
         echo $POOL_JOB-$POOL_ATTEMPT >> {dir}/started; sleep {seconds}
         test $((POOL_JOB % 4)) != 0 || test $POOL_ATTEMPT -ge 1 || kill -KILL $$"
    )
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
    let job = pool.submit(&["--request", "k", "--", "sh", "-c", &script]);
    assert_eq!(
        job,
        pool.submit(&["--request", "k", "--", "sh", "-c", &script])
    );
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
    let job = pool.submit_from("a-thread", &["--vram-mb", "6001", "--", "true"]);
    let status = pool.wait_for(&job, "too big for any machine");
    assert!(status.contains("submitter: a-thread"), "{status}");
    let project = format!("project: {}\n", env!("CARGO_MANIFEST_DIR"));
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
        .command(&["submit", "--request", "k", "--", "true"])
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    drop(listener.accept().unwrap());
    let error = String::from_utf8(client.wait_with_output().unwrap().stderr).unwrap();
    assert!(error.contains("--request k"), "{error}");
}

#[test]
fn killing_the_coordinator_and_kernel_at_any_moment_loses_nothing() {
    const JOBS: usize = 16;
    let mut pool = Pool::coordinator(&[json!({"cores": 2}), json!({"cores": 2})], 30);
    pool.worker(0);
    pool.worker(1);
    let script = tracked_script(&pool, 0.3);
    let mut unsent: Vec<String> = (0..JOBS).map(|n| n.to_string()).collect();
    let db = pool.db();
    let begun = Instant::now();
    let mut round = 0;
    while round < 30 || pool.count("outcome = 'completed'") < JOBS {
        assert!(
            begun.elapsed() < Duration::from_secs(40),
            "{}",
            pool.run(&["status"]).1
        );
        let sending: Vec<(String, Child)> = unsent
            .drain(..unsent.len().min(3))
            .map(|key| {
                let client = pool
                    .command(&["submit", "--request", &key, "--", "sh", "-c", &script])
                    .stdout(Stdio::null())
                    .stderr(Stdio::null())
                    .spawn()
                    .unwrap();
                (key, client)
            })
            .collect();
        wait_for_saves(&db, 1 + round % 4);
        if round % 3 == 0 {
            pool.kill_kernel();
        } else {
            pool.kill_coordinator();
            pool.restart_coordinator();
        }
        for (key, mut client) in sending {
            if !client.wait().unwrap().success() {
                unsent.push(key);
            }
        }
        round += 1;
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
    let left = std::fs::read_dir(pool.dir.join("data").join(pool.name(0))).unwrap();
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
    let script = tracked_script(&pool, 0.3);
    for _ in 0..JOBS {
        pool.submit(&["--", "sh", "-c", &script]);
    }
    pool.wait("all completed", |p| {
        p.count("outcome = 'completed'") == JOBS
    });
    assert_eq!(assert_no_attempt_ran_twice(&pool), JOBS + JOBS / 4);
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
    let script = tracked_script(&pool, 1.5);
    for _ in 0..JOBS {
        pool.submit(&["--", "sh", "-c", &script]);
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
    pool.kill_coordinator();
    assert_history_gives_saved_state(&pool);
}
