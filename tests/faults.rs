use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU32, Ordering};
use std::time::{Duration, Instant};

const KERNEL: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/lean/.lake/build/bin/poolkernel"
);
static NEXT: AtomicU32 = AtomicU32::new(0);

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
            .map(|(i, machine)| (format!("{tag}w{i}"), machine.clone()))
            .collect();
        let settings = json!({"listen": format!("127.0.0.1:{port}"), "kernel": KERNEL, "data": "data",
            "keep_days": 30, "give_up_after": 3, "clock_error_seconds": 60,
            "hold_after_minutes": 2, "disk_reserve_mb": 0, "ram_reserve_mb": 0, "machines": machines, "suspect_after_heartbeats": 4,
            "default_job": {"cores": 1, "ram_mb": 64, "vram_mb": 0, "disk_mb": 0}, "time_scale": scale});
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
    fn db(&self) -> rusqlite::Connection {
        rusqlite::Connection::open(self.dir.join("data/pool.db")).unwrap()
    }
    fn name(&self, worker: usize) -> String {
        format!("{}w{worker}", self.tag)
    }
    fn worker(&mut self, worker: usize) {
        let name = self.name(worker);
        self.spawn(&["worker", &name]);
        self.wait("worker", |p| p.is_up(worker));
    }
    fn is_up(&self, worker: usize) -> bool {
        let name = self.name(worker);
        self.run(&["status"])
            .1
            .lines()
            .any(|l| l.contains(&name) && l.contains(" up "))
    }
    /// Starts a worker whose connection works only while the returned switch is on.
    fn worker_on_a_link(&mut self, worker: usize) -> Arc<AtomicBool> {
        let on = Arc::new(AtomicBool::new(true));
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let path = self.dir.join("settings.json");
        let mut settings: Value =
            serde_json::from_str(&std::fs::read_to_string(&path).unwrap()).unwrap();
        settings["listen"] = listener.local_addr().unwrap().to_string().into();
        let linked = self.dir.join("linked.json");
        std::fs::write(&linked, settings.to_string()).unwrap();
        let (switch, port) = (on.clone(), self.port);
        std::thread::spawn(move || {
            for near in listener.incoming().flatten() {
                if switch.load(Ordering::Relaxed) {
                    let far = TcpStream::connect(format!("127.0.0.1:{port}")).unwrap();
                    let (mut near_in, mut far_out) =
                        (near.try_clone().unwrap(), far.try_clone().unwrap());
                    std::thread::spawn(move || std::io::copy(&mut near_in, &mut far_out));
                    std::thread::spawn(move || std::io::copy(&mut &far, &mut &near));
                }
            }
        });
        let name = self.name(worker);
        let child = self
            .command(&["worker", &name])
            .env("POOL_SETTINGS", linked)
            .stdout(Stdio::null())
            .spawn()
            .unwrap();
        self.children.push(child);
        self.wait("worker", |p| p.is_up(worker));
        on
    }
    fn command(&self, args: &[&str]) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_pool"));
        c.args(args)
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
    fn submit(&self, args: &[&str]) -> String {
        let (ok, out) = self.run(&[&["submit"], args].concat());
        assert!(ok);
        out.trim().strip_prefix("job ").unwrap().into()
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
}

#[test]
fn a_job_that_always_fails_is_given_up() {
    let pool = Pool::start();
    let job = pool.submit(&["--", "sh", "-c", "echo broken; exit 7"]);
    let status = pool.wait_for(&job, "gave up");
    assert!(
        status.contains("fails: 3") && status.contains("exit: 7"),
        "{status}"
    );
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
fn replaying_the_history_gives_the_saved_state() {
    let pool = Pool::start();
    pool.kill_kernel();
    let done = pool.submit(&["--", "true"]);
    let cancelled = pool.submit(&["--", "sleep", "600"]);
    pool.wait_for(&done, "completed");
    pool.run(&["cancel", &cancelled]);
    pool.wait_for(&cancelled, "cancelled");
    assert_history_gives_saved_state(&pool);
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
    let first = format!("echo first >> {}; test $POOL_ATTEMPT = 1", order.display());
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
    let job = pool.submit(&["--vram-mb", "6001", "--from", "tester", "--", "true"]);
    assert!(
        pool.wait_for(&job, "too big for any machine")
            .contains("submitter: tester")
    );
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
    let systemctl = |args: &[&str]| {
        let out = Command::new("systemctl")
            .arg("--user")
            .args(args)
            .output()
            .unwrap();
        String::from_utf8(out.stdout).unwrap()
    };
    assert_eq!(
        systemctl(&["show", "--property=CPUWeight", "--value", &unit]).trim(),
        "200"
    );
    systemctl(&["kill", "--signal=KILL", &unit]);
    assert!(pool.wait_for(&job, "completed").contains("fails: 1"));
}

#[test]
fn jobs_stop_with_their_worker_and_finish_after_it_returns() {
    let mut pool = Pool::start();
    let script = "test $POOL_ATTEMPT = 1 && exit; trap '' TERM; setsid sleep 600 & sleep 600";
    let job = pool.submit(&["--", "sh", "-c", script]);
    pool.wait("start", |p| p.units().contains("running"));
    pool.children[1].kill().unwrap();
    pool.children[1].wait().unwrap();
    pool.wait("stopped with the worker", |p| {
        !p.units().contains("active running")
    });
    pool.worker(0);
    pool.wait_for(&job, "completed");
}

#[test]
fn a_job_over_its_memory_is_stopped_without_hurting_others() {
    let pool = Pool::with(json!({"cores": 2}));
    let neighbour = pool.submit(&["--", "sleep", "3"]);
    let greedy = pool.submit(&["--", "python3", "-c", "x = bytearray(300 * 1024 * 1024)"]);
    let status = pool.wait_for(&greedy, "gave up");
    assert!(status.contains("more memory than it booked"), "{status}");
    assert!(pool.wait_for(&neighbour, "completed").contains("fails: 0"));
}

#[test]
fn submitters_take_turns_when_the_machine_is_full() {
    let pool = Pool::with(json!({"cores": 1}));
    let order = pool.dir.join("order");
    let submit = |who: &str| {
        let script = format!("echo {who} >> {}; sleep 1", order.display());
        pool.submit(&["--from", who, "--", "sh", "-c", &script])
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

    link.store(false, Ordering::Relaxed);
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
    link.store(true, Ordering::Relaxed);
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
    let dir = pool.dir.display().to_string();
    let script = format!(
        "exec 9> {dir}/lock-$POOL_JOB; flock -n 9 || echo >> {dir}/overlap
         echo $POOL_JOB-$POOL_ATTEMPT >> {dir}/started; sleep 0.3
         test $((POOL_JOB % 4)) != 0 || test $POOL_ATTEMPT = 1"
    );
    let count = |pool: &Pool, filter: &str| -> usize {
        let sql = format!("SELECT count(*) FROM jobs WHERE {filter}");
        pool.db()
            .query_row(&sql, [], |r| r.get::<_, u32>(0))
            .unwrap() as usize
    };
    let mut unsent: Vec<String> = (0..JOBS).map(|n| n.to_string()).collect();
    let db = pool.db();
    let begun = Instant::now();
    let mut round = 0;
    while round < 30 || count(&pool, "outcome = 'completed'") < JOBS {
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
    let started = std::fs::read_to_string(pool.dir.join("started")).unwrap();
    let distinct: std::collections::HashSet<&str> = started.lines().collect();
    assert_eq!(
        started.lines().count(),
        distinct.len(),
        "an attempt started twice: {started}"
    );
    assert_eq!(distinct.len(), JOBS + JOBS / 4, "{started}");
    assert_eq!(count(&pool, "1"), JOBS);
    assert!(!pool.dir.join("overlap").exists());
    pool.kill_coordinator();
    assert_history_gives_saved_state(&pool);
}
