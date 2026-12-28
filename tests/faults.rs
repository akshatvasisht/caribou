use serde_json::{Value, json};
use std::cell::RefCell;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicU8, AtomicU32, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const KERNEL: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/lean/.lake/build/bin/cariboukernel"
);
static NEXT: AtomicU32 = AtomicU32::new(0);

const CUT: u8 = 0;
const GOOD: u8 = 1;
const BAD: u8 = 2;
const SLOW: u8 = 3;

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
            let _ = near.shutdown(Shutdown::Both);
        });
        if !refused {
            let _ = std::io::copy(&mut input, &mut far);
        }
        return far.shutdown(Shutdown::Write).ok();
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
        (SLOW, _) if request.len() > 50_000 => {}
        (_, 1) => drop(deliver(&request)),
        (_, 2) => {
            let reply = deliver(&request)?;
            deliver(&request);
            near.write_all(reply.as_bytes()).ok()?;
        }
        (_, 3) => {
            drop(near);
            sleep(700);
            deliver(&request);
        }
        _ => near.write_all(deliver(&request)?.as_bytes()).ok()?,
    }
    Some(())
}

fn sleep(ms: u64) {
    std::thread::sleep(Duration::from_millis(ms));
}

fn read(path: impl AsRef<Path>) -> String {
    std::fs::read_to_string(path).unwrap()
}

fn write(path: impl AsRef<Path>, text: &str) {
    std::fs::write(path, text).unwrap();
}

fn lines(path: &Path) -> usize {
    std::fs::read_to_string(path).map_or(0, |s| s.lines().count())
}

fn result(command: &mut Command) -> (i32, String, String) {
    let out = command.output().unwrap();
    let text = |bytes| String::from_utf8(bytes).unwrap();
    let code = out.status.code().unwrap();
    (code, text(out.stdout), text(out.stderr))
}

fn systemctl(args: &[&str]) -> String {
    result(Command::new("systemctl").arg("--user").args(args)).1
}

fn git(folder: &Path, args: &[&str]) -> String {
    let set = "user.name=test user.email=test protocol.file.allow=always";
    let set = set.split(' ').flat_map(|one| ["-c", one]);
    let mut command = Command::new("git");
    let (code, shown, said) = result(command.current_dir(folder).args(set).args(args));
    assert_eq!(code, 0, "{said}");
    shown
}

fn restarts(unit: &str) -> String {
    let shown = systemctl(&["show", "--property=NRestarts", "--value", unit]);
    shown.trim().into()
}

struct Pool {
    dir: PathBuf,
    tag: String,
    port: u32,
    coordinator: Option<Child>,
}

impl Pool {
    fn start() -> Pool {
        Pool::with(json!({}))
    }
    fn with(machine: Value) -> Pool {
        let pool = Pool::coordinator(&[machine], 30);
        pool.worker(0);
        pool
    }
    fn coordinator(machines: &[Value], scale: u32) -> Pool {
        let number = NEXT.fetch_add(1, Ordering::Relaxed);
        let tag = format!("t{}x{number}", std::process::id());
        let dir = std::env::temp_dir().join(format!("caribou-{tag}"));
        std::fs::create_dir_all(dir.join("bin")).unwrap();
        let port = (0..)
            .map(|step| 20000 + (std::process::id() * 10 + number + step * 100) % 10000)
            .find(|port| TcpListener::bind(format!("127.0.0.1:{port}")).is_ok())
            .unwrap();
        let mut named = json!({});
        for (i, machine) in machines.iter().enumerate() {
            let vram = machine.get("vram_mb").cloned().unwrap_or(0.into());
            named[format!("{tag}w{i}")] = machine.clone();
            named[format!("{tag}w{i}")]["vram_mb"] = vram;
        }
        let settings = json!({"listen": format!("127.0.0.1:{port}"), "kernel": KERNEL, "data": dir.join("data"),
            "give_up_after_failures": 3, "learn_from_runs": 5, "spare_memory_percent": 30,
            "keep_machine_clear_after_minutes": 2, "owner_gone_after_minutes": 1, "largest_transfer_mb": 1,
            "ram_reserve_mb": 0, "disk_reserve_mb": 0, "most_time_saving_percent": 50, "machines": named,
            "default_job": {"cores": 1, "ram_mb": 64, "vram_mb": 0}, "time_scale": scale});
        write(dir.join("settings.json"), &settings.to_string());
        let mut pool = Pool {
            dir,
            tag,
            port,
            coordinator: None,
        };
        pool.fake("systemctl", "exec /usr/bin/systemctl \"$@\"");
        pool.restart_with(json!({}));
        pool
    }
    fn kill_coordinator(&mut self) {
        if let Some(mut child) = self.coordinator.take() {
            child.kill().unwrap();
            child.wait().unwrap();
        }
    }
    fn restart_coordinator(&mut self) {
        self.kill_coordinator();
        let mut command = self.command(&["coordinator", "here"]);
        self.coordinator = Some(command.stdout(Stdio::null()).spawn().unwrap());
    }
    fn restart_with(&mut self, settings: Value) {
        for (key, value) in settings.as_object().unwrap() {
            self.set(key, value.clone());
        }
        self.restart_coordinator();
        self.wait("coordinator", |p| p.run(&["status"]).0);
    }
    fn service(&self) -> String {
        format!("cariboucoordinator-{}.service", self.port)
    }
    fn use_systemd(&mut self) {
        self.kill_coordinator();
        assert!(self.run(&["coordinator"]).0);
    }
    fn systemd_restarts_it_after(&self, signal: &str, count: u32) {
        systemctl(&["kill", "--signal", signal, &self.service()]);
        self.wait(signal, |p| {
            restarts(&p.service()) == count.to_string() && p.run(&["status"]).0
        });
    }
    fn kill_kernel(&self) {
        let parent = self.coordinator.as_ref().unwrap().id().to_string();
        result(Command::new("pkill").args(["-KILL", "-P", &parent]));
    }
    fn db(&self) -> rusqlite::Connection {
        rusqlite::Connection::open(self.dir.join("data/caribou.db")).unwrap()
    }
    fn query<T: rusqlite::types::FromSql>(&self, sql: &str) -> T {
        self.db().query_row(sql, [], |r| r.get(0)).unwrap()
    }
    fn count(&self, filter: &str) -> usize {
        self.query::<i64>(&format!("SELECT count(*) FROM jobs WHERE {filter}")) as usize
    }
    fn facts(&self) -> Value {
        self.run(&["status"]);
        let last = "SELECT json_set(json_extract(event, '$.facts'), '$.now', now) FROM events
            WHERE json_extract(event, '$.type') = 'fill' ORDER BY id DESC";
        serde_json::from_str(&self.query::<String>(last)).unwrap()
    }
    fn name(&self, worker: usize) -> String {
        format!("{}w{worker}", self.tag)
    }
    fn kept(&self, worker: usize, what: &str) -> PathBuf {
        self.dir.join("data").join(self.name(worker)).join(what)
    }
    fn output(&self, job: i64) -> PathBuf {
        self.dir.join(format!("data/job-output/{job}-0.log"))
    }
    fn worker(&self, worker: usize) {
        self.worker_with(worker, "settings.json");
    }
    fn worker_with(&self, worker: usize, settings: &str) {
        let mut command = self.command(&["worker", &self.name(worker)]);
        let settings = self.dir.join(settings);
        assert_eq!(result(command.env("CARIBOU_SETTINGS", settings)).0, 0);
        self.wait("worker", |p| p.is(worker, "up"));
    }
    fn worker_unit(&self, worker: usize) -> String {
        format!("caribouworker-{}.service", self.name(worker))
    }
    fn stop_worker(&self, worker: usize) {
        systemctl(&["stop", &self.worker_unit(worker)]);
    }
    fn is(&self, worker: usize, mode: &str) -> bool {
        let (name, mode) = (self.name(worker), format!(" {mode} "));
        let shown = self.run(&["status"]).1;
        shown
            .lines()
            .any(|l| l.contains(&name) && l.contains(&mode))
    }
    fn worker_on_a_link(&self, worker: usize) -> Arc<AtomicU8> {
        let link = Arc::new(AtomicU8::new(GOOD));
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mut settings: Value =
            serde_json::from_str(&read(self.dir.join("settings.json"))).unwrap();
        settings["listen"] = listener.local_addr().unwrap().to_string().into();
        let file = format!("linked{worker}.json");
        write(self.dir.join(&file), &settings.to_string());
        let (mode, port) = (link.clone(), self.port);
        std::thread::spawn(move || {
            for (number, near) in listener.incoming().flatten().enumerate() {
                let mode = mode.load(Ordering::Relaxed);
                std::thread::spawn(move || carry(near, port, mode, number));
            }
        });
        self.worker_with(worker, &file);
        link
    }
    fn signal_worker(&self, worker: usize, signal: &str) {
        let signal = format!("--signal={signal}");
        systemctl(&["kill", &signal, &self.worker_unit(worker)]);
    }
    fn fake(&self, tool: &str, script: &str) -> PathBuf {
        let path = self.dir.join("bin").join(tool);
        let script = script.replace("DIR", self.dir.to_str().unwrap());
        let until_reboot = match tool {
            "systemctl" => "case \"$*\" in *able*) set -- --runtime \"$@\";; esac",
            _ => "",
        };
        write(&path, &format!("#!/bin/sh\n{until_reboot}\n{script}\n"));
        std::fs::set_permissions(&path, PermissionsExt::from_mode(0o755)).unwrap();
        path
    }
    fn jobs_start_with(&self, options: &str) {
        let run = "exec /usr/bin/systemd-run";
        let script =
            format!("case \"$*\" in *--scope*) {run} {options} \"$@\";; esac; {run} \"$@\"");
        self.fake("systemd-run", &script);
    }
    fn command(&self, args: &[&str]) -> Command {
        let path = std::env::var("PATH").unwrap();
        let mut c = Command::new(env!("CARGO_BIN_EXE_caribou"));
        c.args(args)
            .current_dir(&self.dir)
            .env("PATH", format!("{}/bin:{path}", self.dir.display()))
            .env_remove("T3CODE_THREAD_ID")
            .env("CARIBOU_SETTINGS", self.dir.join("settings.json"));
        c
    }
    fn run(&self, args: &[&str]) -> (bool, String) {
        let (code, shown, _) = result(&mut self.command(args));
        (code == 0, shown)
    }
    fn run_in(&self, folder: &Path, args: &[&str]) -> (i32, String, String) {
        result(self.command(&[&["run"], args].concat()).current_dir(folder))
    }
    fn run_script(&self, folder: &Path, out: &str, script: &str) -> (i32, String, String) {
        self.run_in(folder, &["--out", out, "--", "sh", "-c", script])
    }
    fn prints(&self, folder: &Path, script: &str, expected: &str) {
        let (code, shown, said) = self.run_in(folder, &["--", "sh", "-c", script]);
        assert_eq!((code, shown.as_str()), (0, expected), "{said}");
    }
    fn submit_from(&self, thread: &str, folder: &Path, args: &[&str]) -> i64 {
        let mut command = self.command(&[&["submit"], args].concat());
        if !thread.is_empty() {
            command.env("T3CODE_THREAD_ID", thread);
        }
        let (code, shown, said) = result(command.current_dir(folder));
        assert_eq!(code, 0, "{said}");
        shown.trim().parse().unwrap()
    }
    fn submit(&self, args: &[&str]) -> i64 {
        self.submit_from("", &self.dir, args)
    }
    fn submit_script(&self, script: &str) -> i64 {
        self.submit(&["--", "sh", "-c", script])
    }
    fn last_job(&self) -> i64 {
        self.query("SELECT max(id) FROM jobs")
    }
    fn cancel(&self, job: i64) {
        assert!(self.run(&["cancel", &job.to_string()]).0);
    }
    fn status(&self, job: i64) -> String {
        self.run(&["status", &job.to_string()]).1
    }
    fn placed(&self, job: i64) -> Option<usize> {
        let shown = self.status(job);
        let first = shown.lines().next().unwrap();
        (0..4).find(|w| first.contains(&format!("placed on {}", self.name(*w))))
    }
    fn stream(&self) -> TcpStream {
        TcpStream::connect(format!("127.0.0.1:{}", self.port)).unwrap()
    }
    fn send(&self, message: &Value) -> Value {
        let mut stream = self.stream();
        stream.write_all(format!("{message}\n").as_bytes()).unwrap();
        let mut answer = String::new();
        BufReader::new(stream).read_line(&mut answer).unwrap();
        serde_json::from_str(&answer).unwrap()
    }
    fn tell(&self, what: &str, worker: usize, mut message: Value) -> Value {
        message["do"] = what.into();
        message["worker"] = self.name(worker).into();
        self.send(&message)
    }
    fn pretend(&self, worker: usize, cores: u32) {
        self.pretend_as_fast(worker, cores, 1);
    }
    fn pretend_as_fast(&self, worker: usize, cores: u32, speed: u32) {
        let capacity = json!({"cores": cores, "ram_mb": 8000, "local": cores});
        let join = json!({"joins": 0, "mode": "up", "capacity": capacity, "speed": speed});
        self.tell("join", worker, join);
    }
    fn beat(&self, worker: usize, running: Value) -> Value {
        self.tell("renew", worker, json!({"running": running}))
    }
    fn is_loaded(&self, worker: usize, busy: u32, ram: u32, disk: u32) {
        let load = json!({"busy_percent": busy, "ram_for_jobs_mb": ram, "disk_free_mb": disk});
        self.tell("renew", worker, json!({"running": [], "load": load}));
    }
    fn finish(&self, worker: usize, job: i64, exit: u32, run_ms: u32) {
        let report =
            json!({"type": "complete", "job": job, "attempt": 0, "exit": exit, "run_ms": run_ms});
        assert_eq!(self.tell("ended", worker, report), json!({}));
        assert_eq!(self.count(&format!("id = {job} AND closed > 0")), 1);
    }
    fn save(&self, worker: usize, job: i64, sent: &str) -> String {
        let name = self.name(worker);
        let save = json!({"do": "save", "worker": name, "job": job, "attempt": 0, "bytes": 5});
        let mut stream = self.stream();
        stream
            .write_all(format!("{save}\n{sent}").as_bytes())
            .unwrap();
        stream.shutdown(Shutdown::Write).unwrap();
        let mut answer = String::new();
        let _ = stream.read_to_string(&mut answer);
        answer
    }
    fn project(&self) -> PathBuf {
        let folder = self.dir.join("project");
        std::fs::create_dir_all(folder.join("part")).unwrap();
        git(&folder, &["init", "--quiet"]);
        write(folder.join(".gitignore"), "made\ncache\n");
        write(folder.join("part/file"), "old\n");
        write(folder.join("gone"), "");
        git(&folder, &["add", "--all"]);
        git(&folder, &["commit", "--quiet", "-m", "first"]);
        write(folder.join("part/file"), "new\n");
        write(folder.join("part/untracked"), "");
        write(folder.join("cache"), "");
        std::fs::remove_file(folder.join("gone")).unwrap();
        folder
    }
    fn set(&self, key: &str, value: Value) {
        let path = self.dir.join("settings.json");
        let mut settings: Value = serde_json::from_str(&read(&path)).unwrap();
        settings[key] = value;
        write(path, &settings.to_string());
    }
    fn wait(&self, what: &str, done: impl Fn(&Pool) -> bool) {
        let begun = Instant::now();
        while !done(self) {
            let shown = || self.run(&["status"]).1;
            assert!(begun.elapsed().as_secs() < 60, "{what}: {}", shown());
            sleep(50);
        }
    }
    fn wait_for(&self, job: i64, state: &str) -> String {
        self.wait(state, |p| {
            let shown = p.status(job);
            shown.lines().next().is_some_and(|l| l.contains(state))
        });
        self.status(job)
    }
    fn wait_for_first_try(&self, job: i64) {
        let shown = self.wait_for(job, "completed");
        assert!(
            shown.contains("attempt 0 on ") && !shown.contains("attempt 1 on "),
            "{shown}"
        );
    }
    fn units(&self) -> String {
        let pattern = format!("caribou-{}w*", self.tag);
        let args = ["list-units", "--all", "--plain", "--no-legend", &pattern];
        systemctl(&args)
    }
    fn wait_for_start(&self) {
        self.wait("start", |p| p.units().contains("running"));
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        self.kill_coordinator();
        let workers = format!("caribouworker-{}w*.service", self.tag);
        let list = [
            "list-unit-files",
            "--plain",
            "--no-legend",
            &workers,
            &self.service(),
        ];
        for unit in systemctl(&list).lines().filter_map(|l| l.split(' ').next()) {
            systemctl(&["disable", "--runtime", "--now", unit]);
        }
        let jobs = format!("caribou-{}w*.scope", self.tag);
        systemctl(&["kill", "--signal=KILL", &jobs]);
        systemctl(&["reset-failed", &jobs, &workers, &self.service()]);
        if !std::thread::panicking() {
            let _ = std::fs::remove_dir_all(&self.dir);
        }
    }
}

fn wait_for_saves(db: &rusqlite::Connection, saves: i64) {
    let last = || -> i64 {
        db.query_row("SELECT count(*) FROM events", [], |r| r.get(0))
            .unwrap()
    };
    let (first, begun) = (last(), Instant::now());
    while last() < first + saves && begun.elapsed() < Duration::from_millis(500) {}
}

fn tracked_script(pool: &Pool, seconds: f32) -> String {
    let dir = pool.dir.display();
    format!(
        "exec 9> {dir}/lock-$CARIBOU_JOB; flock -n 9 || echo >> {dir}/overlap
         echo $CARIBOU_JOB-$CARIBOU_ATTEMPT | tee made >> {dir}/started; sleep {seconds}
         test $CARIBOU_ATTEMPT -ge 1 || for i in 1 2 3 4; do mkdir {dir}/kill$i 2> /dev/null && kill -KILL $$; done; true"
    )
}

fn assert_no_attempt_ran_twice(pool: &Pool) -> usize {
    let started = read(pool.dir.join("started"));
    let distinct: std::collections::HashSet<&str> = started.lines().collect();
    assert_eq!(started.lines().count(), distinct.len(), "{started}");
    assert!(!pool.dir.join("overlap").exists(), "{started}");
    distinct.len()
}

fn assert_history_gives_saved_state(pool: &Pool) {
    let (db, saved) = (pool.db(), "SELECT json FROM state");
    let mut kernel = Command::new(KERNEL)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = kernel.stdin.take().unwrap();
    let mut output = BufReader::new(kernel.stdout.take().unwrap()).lines();
    let mut state = json!({"nodes": [], "queue": [], "alloc": [], "next": 0, "clock": 0});
    let events = "SELECT json_object('now', now, 'event', json(event)) FROM events
        WHERE id <= (SELECT last_event FROM state) ORDER BY id";
    let mut query = db.prepare(events).unwrap();
    let mut rows = query.query([]).unwrap();
    while let Some(row) = rows.next().unwrap() {
        let mut step: Value = serde_json::from_str(&row.get::<_, String>(0).unwrap()).unwrap();
        step["state"] = state;
        writeln!(input, "{step}").unwrap();
        let answer: Value = serde_json::from_str(&output.next().unwrap().unwrap()).unwrap();
        state = answer["state"].clone();
    }
    let saved: Value = serde_json::from_str(&pool.query::<String>(saved)).unwrap();
    assert_eq!(state, saved);
    drop(input);
    kernel.wait().unwrap();
}

#[test]
fn a_cancelled_job_keeps_the_end_of_its_output() {
    let pool = Pool::coordinator(&[json!({})], 20);
    pool.set("largest_transfer_mb", json!(100));
    pool.worker(0);
    let printed = pool.dir.join("printed");
    let script = format!(
        "head -c 20000000 /dev/zero; echo THE END; touch {}; sleep 600",
        printed.display()
    );
    let job = pool.submit_script(&script);
    pool.wait("printed", |_| printed.exists());
    pool.cancel(job);
    let log = pool.kept(0, &format!("attempts/{job}-0.log"));
    pool.wait("sent", |_| !log.exists());
    let stored = std::fs::read(pool.output(job)).unwrap();
    assert!(stored.ends_with(b"THE END\n"), "{} bytes", stored.len());
    assert!(pool.status(job).contains("cancelled"));
    assert_eq!(pool.query::<i64>("SELECT count(*) FROM attempts"), 1);
}

#[test]
fn cancel_stops_the_whole_job() {
    let pool = Pool::start();
    let script = "trap '' TERM; setsid sleep 600 & sleep 600";
    let job = pool.submit(&["--cores", "2", "--", "sh", "-c", script]);
    pool.wait_for_start();
    let unit = format!("caribou-{}-{job}-0.scope", pool.name(0));
    let weight = systemctl(&["show", "--property=CPUWeight", "--value", &unit]);
    assert_eq!(weight.trim(), "200");
    pool.cancel(job);
    pool.wait_for(job, "cancelled");
    pool.wait("stop", |p| p.units().is_empty());
}

#[test]
fn a_job_that_no_machine_could_ever_run_is_refused() {
    let pool = Pool::with(json!({"vram_mb": 6000}));
    let folder = pool.project();
    let (code, _, said) = pool.run_in(&folder, &["--vram-mb", "6001", "--", "true"]);
    assert!(
        code == 125 && said.contains("more than any machine"),
        "{said}"
    );
    let args = ["--vram-mb", "6000", "--", "true"];
    let job = pool.submit_from("a-thread", &folder.join("part"), &args);
    let status = pool.wait_for(job, "completed");
    let lends = " 6000 MB of GPU memory";
    assert!(pool.run(&["status"]).1.contains(lends));
    let project = format!("project: {}\n", folder.display());
    assert!(status.contains("submitter: a-thread") && status.contains(&project));
}

#[test]
fn only_a_job_that_books_the_gpu_sees_it() {
    let pool = Pool::with(json!({"vram_mb": 6000}));
    let folder = pool.project();
    let show = "echo ${CUDA_VISIBLE_DEVICES-all}";
    let setup = json!({"scripts": [{"command": show, "runOnWorktreeCreate": true}]});
    write(folder.join("t3.json"), &setup.to_string());
    let (_, shown, said) = pool.run_in(&folder, &["--", "sh", "-c", show]);
    assert_eq!(shown, "all\n-1\n");
    assert!(said.contains("GPU hidden"), "{said}");
    let (_, shown, said) = pool.run_in(&folder, &["--vram-mb", "1", "--", "sh", "-c", show]);
    assert_eq!(shown, "all\n");
    assert!(!said.contains("GPU hidden"), "{said}");
}

#[test]
fn a_frozen_worker_takes_its_jobs_down_and_comes_back() {
    let pool = Pool::start();
    let script = "test $CARIBOU_ATTEMPT != 0 && exit; trap '' TERM; setsid sleep 600 & sleep 600";
    let job = pool.submit_script(script);
    let first = format!("caribou-{}-{job}-0.scope", pool.name(0));
    let active = |_: &Pool| systemctl(&["is-active", &first]).trim() == "active";
    pool.wait("start", active);
    pool.signal_worker(0, "STOP");
    pool.wait("stopped", |p| !active(p));
    let shown = pool.wait_for(job, "completed");
    assert!(shown.contains(": its machine was lost\n"), "{shown}");
}

#[test]
fn a_job_that_prints_while_its_worker_dies_is_tried_again() {
    let pool = Pool::start();
    let job = pool.submit_script("test $CARIBOU_ATTEMPT = 1 || yes");
    pool.wait("start", |p| p.status(job).contains("tail: y"));
    pool.signal_worker(0, "KILL");
    pool.wait_for(job, "completed");
}

#[test]
fn a_job_over_its_memory_is_stopped_without_hurting_others() {
    let pool = Pool::with(json!({"cores": 2}));
    let child = "python3 -c 'bytearray(300 * 1024 * 1024)'; true";
    let hidden = pool.submit_script(child);
    let status = pool.wait_for(hidden, "completed");
    assert!(status.contains("higher --ram-mb"), "{status}");
    let neighbour = pool.submit(&["--", "sleep", "3"]);
    let script = "python3 -c 'print(\"said\"); x = bytearray(300 * 1024 * 1024)'; exit 5";
    let greedy = pool.submit_script(script);
    let status = pool.wait_for(greedy, "out of memory");
    assert!(
        status.contains("said\n")
            && status.contains("limit of 64 MB of memory. Run it again with --ram-mb 256")
    );
    let (code, _, said) = result(&mut pool.command(&["attach", &greedy.to_string()]));
    assert!(code == 125 && said.ends_with(" s\n"), "{said}");
    assert!(status.contains(", peak 64 MB"), "{status}");
    pool.wait_for_first_try(neighbour);
}

#[test]
fn a_job_is_tried_again_if_its_machine_ran_out_of_memory() {
    let pool = Pool::coordinator(&[json!({"ram_mb": 2000})], 30);
    let slice = format!("caribou{}.slice", pool.tag);
    pool.jobs_start_with(&format!("--slice={slice}"));
    pool.worker(0);
    systemctl(&["set-property", "--runtime", &slice, "MemoryMax=100M"]);
    let greedy = "bytearray(300 * 1024 * 1024)";
    let job = pool.submit(&["--ram-mb", "1000", "--", "python3", "-c", greedy]);
    let status = pool.wait_for(job, "waiting to try again");
    systemctl(&["stop", &slice]);
    assert!(status.contains("its machine ran out of memory"), "{status}");
}

#[test]
fn a_machine_takes_no_work_while_something_there_cannot_be_killed() {
    let pool = Pool::coordinator(&[json!({"cores": 1})], 30);
    pool.jobs_start_with("--property=SendSIGKILL=no --property=TimeoutStopSec=1");
    pool.worker(0);
    let stuck = pool.dir.join("stuck");
    let script = format!(
        "trap '' TERM; echo $$ > {}; while :; do sleep 0.1; done",
        stuck.display()
    );
    let job = pool.submit_script(&script);
    pool.wait("start", |_| lines(&stuck) == 1);
    pool.cancel(job);
    let next = pool.submit(&["--", "true"]);
    sleep(3000);
    assert!(!pool.status(next).contains("completed"));
    result(Command::new("kill").args(["-KILL", read(&stuck).trim()]));
    pool.wait_for(next, "completed");
}

#[test]
fn jobs_of_a_worker_that_was_stopped_need_not_wait_for_its_lease() {
    let pool = Pool::coordinator(&[json!({"cores": 2})], 10);
    let slow = "for arg; do case $arg in *.order) grep -q slow $arg && trap '' TERM;; esac; done";
    pool.fake(
        "systemd-run",
        &format!("{slow}; exec /usr/bin/systemd-run \"$@\""),
    );
    pool.worker(0);
    let job = pool.submit(&["--", "sleep", "600"]);
    pool.submit_script("sleep 600 # slow");
    pool.wait("start", |p| p.units().matches("running").count() == 2);
    pool.stop_worker(0);
    let shown = pool.wait_for(job, "waiting: the owner of");
    assert!(
        shown.contains("stopped it") && pool.units().is_empty(),
        "{shown}"
    );
    let failed = "SELECT count(*) FROM attempts WHERE fault IS NOT NULL";
    assert_eq!(pool.query::<i64>(failed), 0, "{shown}");
    pool.worker(0);
    pool.wait_for_start();
}

#[test]
fn a_machine_deletes_unused_copies_when_its_disk_is_nearly_full() {
    let mut pool = Pool::coordinator(&[], 30);
    let full = pool.dir.join("full");
    pool.fake(
        "df",
        "case \"$*\" in *DIR/data/t*) test -e DIR/full && echo 0 && exit;; esac; echo 9",
    );
    pool.restart_with(json!({"disk_reserve_mb": 5}));
    pool.worker(0);
    pool.prints(&pool.project(), "echo ran", "ran\n");
    let copies = || std::fs::read_dir(pool.kept(0, "copies")).unwrap().count();
    assert_eq!(copies(), 1);
    write(&full, "");
    pool.wait("deleted", |p| {
        copies() == 0 && p.run(&["status"]).1.contains(" 0 MB of disk free")
    });
    let job = pool.submit(&["--", "true"]);
    pool.wait_for(job, "is nearly full");
    std::fs::remove_file(full).unwrap();
    pool.wait_for(job, "completed");
}

#[test]
fn a_machine_fetches_only_what_changed() {
    let pool = Pool::start();
    let folder = pool.project();
    let other = pool.dir.join("other");
    git(&folder, &["worktree", "add", other.to_str().unwrap()]);
    (0..200).for_each(|n| write(folder.join(format!("part/{n}")), &n.to_string()));
    let fetched = |folder: &Path| {
        pool.prints(folder, "true", "");
        let counts = git(&pool.kept(0, "copies/0/code"), &["count-objects", "-v"]);
        let packed = counts.lines().find_map(|l| l.strip_prefix("in-pack: "));
        packed.unwrap().parse::<u32>().unwrap()
    };
    let first = fetched(&folder);
    write(folder.join("part/file"), "newer\n");
    assert!(first > 200 && fetched(&other) == first && fetched(&folder) == first);
}

#[test]
fn a_slow_link_gets_long_output_through() {
    let pool = Pool::coordinator(&[json!({})], 30);
    pool.worker_on_a_link(0).store(SLOW, Ordering::Relaxed);
    let job = pool.submit_script("head -c 400000 /dev/zero | tr '\\0' a");
    pool.wait_for(job, "completed");
    assert_eq!(read(pool.output(job)).len(), 400_000);
}

#[test]
fn output_that_is_refused_holds_back_no_other_job() {
    let pool = Pool::with(json!({"cores": 2}));
    let go = pool.dir.join("go");
    let script = "until [ -e GO ]; do sleep 0.02; done; while echo x; do sleep 0.1; done";
    let job = pool.submit_script(&script.replace("GO", go.to_str().unwrap()));
    pool.wait_for_start();
    std::fs::create_dir(pool.output(job)).unwrap();
    write(&go, "");
    let other = pool.submit(&["--", "true"]);
    pool.wait_for(other, "completed");
}

#[test]
fn a_worker_that_cannot_join_says_why_and_is_watched() {
    let mut pool = Pool::coordinator(&[json!({})], 30);
    pool.kill_coordinator();
    let shown = result(&mut pool.command(&["worker", &pool.name(0)])).1;
    assert!(
        shown.starts_with("started and waiting to join: ") && shown.contains("caribou coordinator"),
        "{shown}"
    );
    pool.signal_worker(0, "STOP");
    pool.wait("started again", |p| restarts(&p.worker_unit(0)) == "1");
}

#[test]
fn a_git_error_is_not_taken_for_a_folder_without_git() {
    let pool = Pool::coordinator(&[], 30);
    let mut submit = pool.command(&["submit", "--", "true"]);
    submit.env("GIT_TEST_ASSUME_DIFFERENT_OWNER", "1");
    let (code, _, said) = result(submit.current_dir(pool.project()));
    assert!(code == 125 && said.contains("dubious ownership"), "{said}");
    let old = "case \"$*\" in *--attr-source*) echo unknown option >&2; exit 129; esac";
    pool.fake("git", &format!("{old}; exec /usr/bin/git \"$@\""));
    assert!(!pool.run(&["worker", &pool.name(0)]).0);
    let said = pool.run_in(&pool.project(), &["--", "true"]).2;
    assert!(said.contains("needs Git 2.41"), "{said}");
}

#[test]
fn of_output_past_the_limit_only_the_end_is_kept() {
    let pool = Pool::start();
    let job = pool.submit_script("yes | head -c 3000000; echo why; exit 3");
    assert!(pool.wait_for(job, "failed").contains("exit code 3"));
    let output = read(pool.output(job));
    assert!(output.contains("only the end is kept\ny\n") && output.ends_with("y\nwhy\n"));
    assert!(output.len() < 1_200_000);
}

#[test]
fn an_unanswered_submit_can_be_repeated_safely() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.kill_coordinator();
    let listener = TcpListener::bind(format!("127.0.0.1:{}", pool.port)).unwrap();
    let mut client = pool.command(&["submit", "--", "true"]);
    let client = client.stdout(Stdio::piped()).spawn().unwrap();
    let mut first = String::new();
    let mut asked = BufReader::new(listener.accept().unwrap().0);
    asked.read_line(&mut first).unwrap();
    let silent = result(&mut pool.command(&["status"])).2;
    assert!(silent.contains("took too long to answer"), "{silent}");
    drop((asked, listener));
    pool.restart_coordinator();
    let printed = client.wait_with_output().unwrap().stdout;
    let job = pool.last_job();
    assert_eq!(printed, format!("{job}\n").as_bytes());
    let again = pool.send(&serde_json::from_str(&first).unwrap());
    assert_eq!(again["job"], job);
    assert_eq!(pool.count("true"), 1);
}

#[test]
fn killing_the_coordinator_and_kernel_at_any_moment_loses_nothing() {
    const JOBS: usize = 16;
    let mut pool = Pool::coordinator(&[json!({"cores": 2}), json!({"cores": 2})], 30);
    pool.worker(0);
    pool.worker(1);
    let script = tracked_script(&pool, 0.3);
    let mut clients: Vec<Child> = Vec::new();
    let (db, begun) = (pool.db(), Instant::now());
    let mut round = 0;
    while round < 30 || pool.count("outcome = 'completed'") < JOBS {
        assert!(
            begun.elapsed().as_secs() < 40,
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
            pool.restart_coordinator();
        }
        round += 1;
    }
    for mut client in clients {
        assert!(client.wait().unwrap().success());
    }
    assert_eq!(assert_no_attempt_ran_twice(&pool), JOBS + 4);
    assert_eq!(pool.count("true"), JOBS);
    pool.kill_coordinator();
    assert_history_gives_saved_state(&pool);
}

#[test]
fn a_late_join_does_not_take_back_running_jobs() {
    let pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 4);
    let job = pool.submit(&["--", "true"]);
    pool.pretend(0, 8);
    let shown = pool.status(job);
    assert!(
        shown.contains("placed on") && !shown.contains("attempt 0"),
        "{shown}"
    );

    let mut attach = pool.command(&["attach", &job.to_string()]);
    let mut attach = attach.stderr(Stdio::piped()).spawn().unwrap();
    let mut said = BufReader::new(attach.stderr.take().unwrap()).lines();
    let mut next = || said.next().unwrap().unwrap();
    let placed = next();
    assert!(placed.contains("placed on"), "{placed}");
    let capacity = json!({"cores": 8, "ram_mb": 8000, "local": 8});
    let join = json!({"joins": 1, "mode": "up", "capacity": capacity, "speed": 1});
    pool.tell("join", 0, join);
    assert!(next().contains("attempt 0 on"));
    pool.cancel(job);
    assert_eq!(next(), placed, "it started again on the same machine");
    attach.wait().unwrap();
}

#[test]
fn no_query_reads_every_finished_job() {
    let pool = Pool::coordinator(&[], 1);
    let small = ["state", "nodes", "events", "json_each", "CONSTANT"];
    let (db, source) = (pool.db(), include_str!("../src/coordinator.rs"));
    let kinds = ["SELECT ", "UPDATE ", "DELETE ", "INSERT ", "WITH "];
    let queries = source
        .split('"')
        .filter(|text| kinds.iter().any(|k| text.starts_with(k)));
    for query in queries {
        let mut plan = db.prepare(&format!("EXPLAIN QUERY PLAN {query}")).unwrap();
        let mut steps = plan.raw_query();
        while let Some(step) = steps.next().unwrap() {
            let step: String = step.get("detail").unwrap();
            let mut words = step.split(' ');
            let [how, table] = [(); 2].map(|()| words.next().unwrap_or(""));
            let first = words.find_map(|word| word.strip_prefix('('));
            let range = table != "events"
                && first.is_some_and(|by| by.replace("<expr>", "").contains(['<', '>']));
            let all = how == "SCAN" && !table.starts_with('(') && !small.contains(&table)
                || how == "SEARCH" && range && !query.contains(" LIMIT ")
                || step.ends_with("(project=?)");
            assert!(!all, "{step}, in {query}");
        }
    }
}

#[test]
fn output_arrives_while_a_job_runs_and_is_exact() {
    let pool = Pool::start();
    let copy = pool.dir.join("copy");
    let script = "echo early; sleep 2; head -c 700000 /dev/urandom | tee COPY; sleep 0.2; echo end | tee -a COPY";
    let job = pool.submit_script(&script.replace("COPY", copy.to_str().unwrap()));
    pool.wait("early output", |p| {
        let status = p.status(job);
        status.contains("placed on") && status.contains("tail: early")
    });
    pool.wait("end", |p| p.count("outcome = 'completed'") == 1);
    let repeated = json!({"job": job, "attempt": 0, "at": 0, "text": "early\n"});
    pool.tell("output", 0, repeated);
    let expected = [b"early\n", std::fs::read(copy).unwrap().as_slice()].concat();
    assert!(std::fs::read(pool.output(job)).unwrap() == expected);
    let left = std::fs::read_dir(pool.kept(0, "attempts")).unwrap();
    assert_eq!(left.count(), 0);
}

fn is_on_disk(file: &Path) -> bool {
    let (code, blocks, _) = result(Command::new("filefrag").arg("-v").arg(file));
    code == 0 && !blocks.contains("delalloc")
}

#[test]
fn an_output_is_on_disk_before_its_job_has_ended() {
    let pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 1);
    let job = pool.submit(&["--", "true"]);
    let output = pool.output(job);
    let sent = json!({"job": job, "attempt": 0, "at": 0, "text": "all of it\n"});
    pool.tell("output", 0, sent);
    assert!(!is_on_disk(&output));
    let allow = |mode| {
        std::fs::set_permissions(&output, PermissionsExt::from_mode(mode)).unwrap();
    };
    allow(0o000);
    let ended = json!({"type": "complete", "job": job, "attempt": 0, "exit": 0, "run_ms": 1});
    pool.tell("ended", 0, ended);
    assert_eq!(pool.count("closed IS NULL"), 1);
    allow(0o600);
    pool.finish(0, job, 0, 1);
    assert!(is_on_disk(&output));
}

#[test]
fn code_and_results_are_on_disk_once_they_are_stored() {
    let pool = Pool::coordinator(&[], 1);
    pool.submit_from("", &pool.project(), &["--", "true"]);
    let kinds = ["objects", "refs"].map(|kind| pool.dir.join("data/code.git").join(kind));
    let (_, stored, _) = result(Command::new("find").args(&kinds).args(["-type", "f"]));
    assert!(stored.lines().count() > 3, "{stored}");
    for file in stored.lines() {
        assert!(is_on_disk(Path::new(file)), "{file}");
    }
}

#[test]
fn a_random_mix_of_every_fault_still_finishes_every_job() {
    const JOBS: usize = 16;
    let seed = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let mut state = seed.as_nanos() as u64 | 1;
    println!("seed {state}");
    let mut random = |below: u64| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % below) as usize
    };
    let mut pool = Pool::coordinator(&[json!({"cores": 2}), json!({"cores": 2})], 30);
    let links = [pool.worker_on_a_link(0), pool.worker_on_a_link(1)];
    let (script, folder) = (tracked_script(&pool, 1.0), pool.project());
    let args = ["--out", "made", "--", "sh", "-c", &script];
    let jobs = [(); JOBS].map(|()| pool.submit_from("", &folder, &args));
    let db = pool.db();
    let mut killable = 1;
    for _ in 0..25 {
        let worker = random(2);
        match random(6) {
            0 | 1 => links[worker].store(random(3) as u8, Ordering::Relaxed),
            2 => pool.restart_coordinator(),
            3 => pool.kill_kernel(),
            4 => pool.signal_worker(worker, ["KILL", "STOP"][random(2)]),
            _ => {
                let units = pool.units();
                for unit in units.split_whitespace().take(killable) {
                    systemctl(&["kill", "--signal=KILL", unit]);
                    killable = 0;
                }
            }
        }
        wait_for_saves(&db, 1 + random(6) as i64);
    }
    for link in &links {
        link.store(GOOD, Ordering::Relaxed);
    }
    pool.wait("all closed", |p| p.count("closed IS NOT NULL") == JOBS);
    assert_no_attempt_ran_twice(&pool);
    let completed = pool.count("outcome = 'completed'");
    assert_eq!(completed, JOBS, "{}", pool.run(&["status"]).1);
    for job in jobs {
        assert!(pool.run(&["attach", &job.to_string()]).0);
        let finished =
            format!("SELECT attempt FROM attempts WHERE job = {job} AND how = 'completed'");
        let finished: i64 = pool.query(&finished);
        assert_eq!(read(folder.join("made")), format!("{job}-{finished}\n"));
    }
    pool.kill_coordinator();
    assert_history_gives_saved_state(&pool);
}

#[test]
fn run_sends_the_code_as_it_is_and_brings_results_back() {
    let pool = Pool::start();
    let folder = pool.project();
    write(folder.join(".gitattributes"), "made/** text\n");
    let setup = json!({"scripts": [{"name": "Dev", "command": "false"},
        {"name": "Setup", "command": "echo setting up; echo >> cache", "runOnWorktreeCreate": true}]});
    write(folder.join("t3.json"), &setup.to_string());
    let script = "cat file; ls; ls ..; wc -l < ../cache; touch left; mkdir -p ../made/deep
        printf '1\\r\\n' > ../made/deep/result; echo changed > file; exit 3";
    let args = [
        "--out", "../made", "--out", "file", "--", "sh", "-c", script,
    ];
    let (code, shown, said) = pool.run_in(&folder.join("part"), &args);
    let expected = "setting up\nnew\nfile\nuntracked\ncache\npart\nt3.json\n1\n";
    assert_eq!((code, shown.as_str()), (3, expected), "{said}");
    let job = pool.last_job();
    let first = said.lines().next().unwrap_or_default();
    assert!(first.contains(&format!("caribou status {job}")), "{said}");
    let last = said.lines().last().unwrap_or_default();
    assert!(
        last.starts_with(&format!("caribou: job {job} failed after "))
            && last.ends_with(" s, exit code 3"),
        "{said}"
    );
    let blamed = "outcome = 'failed' AND (SELECT fault FROM attempts) = 'job'";
    assert_eq!(pool.count(blamed), 1);
    assert_eq!(read(folder.join("made/deep/result")), "1\r\n");
    assert_eq!(read(folder.join("part/file")), "changed\n");
    assert!(!folder.join("part/left").exists());

    let expected = ".:\ncache\nmade\npart\nt3.json\n\npart:\nfile\nuntracked\n1\n";
    pool.prints(&folder, "ls . part; wc -l < cache", expected);
    assert_eq!(git(&folder, &["diff", "--cached"]), "", "the index changed");
}

#[test]
fn a_command_in_parts_runs_once_for_each() {
    let pool = Pool::with(json!({"cores": 2}));
    let folder = pool.project();
    let parts = |out: &str, script: &str| {
        let args = ["--parts", "3", "--out", out, "--", "sh", "-c", script];
        pool.run_in(&folder, &args)
    };
    let script = "mkdir -p made; echo part {part}; echo {part} > made/{part}
        echo same > made/same; exit $(({part} % 3 * 2))";
    let (code, shown, said) = parts("made", script);
    assert_eq!((code, &*shown), (4, "part 1\npart 2\npart 3\n"), "{said}");
    let first: i64 = pool.query("SELECT min(id) FROM jobs");
    let end = said.lines().last().unwrap();
    assert!(
        end.contains(&format!("3 jobs, exit code 4, failed: [{first}, ")),
        "{said}"
    );
    for part in ["1", "2", "3"] {
        assert_eq!(read(folder.join("made").join(part)).trim(), part);
    }
    assert_eq!(parts("cache-{part}", "echo {part} > cache-{part}").0, 0);
    assert_eq!(read(folder.join("cache-3")), "3\n");

    let (code, _, said) = parts("made", "mkdir -p made; echo {part} > made/name");
    assert!(
        code == 125 && said.contains("different made/name"),
        "{said}"
    );
    assert_eq!(read(folder.join("made/name")), "1\n");
    let (code, _, said) = parts("made", "true");
    assert!(code == 125 && said.contains("needs {part}"), "{said}");
}

#[test]
fn ordinary_projects_of_every_shape_arrive() {
    use std::os::unix::ffi::OsStrExt;
    let pool = Pool::start();
    let folder = pool.project();
    let odd = std::ffi::OsStr::from_bytes(b"caf\xe9");
    write(folder.join(odd), "");
    for attributes in [".gitattributes", ".git/info/attributes"] {
        write(folder.join(attributes), "secret filter=shift.one\n");
    }
    write(folder.join("secret"), "hello\n");
    git(&folder, &["config", "filter.shift.one.clean", "tr a-y b-z"]);
    git(
        &folder,
        &["config", "filter.shift.one.smudge", "tr b-z a-y"],
    );
    git(&folder, &["add", "--all"]);
    git(&folder, &["commit", "--quiet", "-m", "second"]);
    let script = "cat secret; echo made > secret";
    let (_, printed, said) = pool.run_script(&folder, "secret", script);
    assert_eq!(printed, "hello\n", "{said}");
    assert_eq!(read(folder.join("secret")), "made\n");

    let ignored = folder.join("cache");
    std::fs::remove_file(&ignored).unwrap();
    std::fs::create_dir(&ignored).unwrap();
    pool.prints(&ignored, "echo here", "here\n");

    let from = format!("file://{}", folder.display());
    git(
        &pool.dir,
        &["clone", "--quiet", "--depth=1", &from, "a:shallow"],
    );
    let shallow = pool.dir.join("a:shallow");
    pool.prints(&shallow, "cat part/file", "new\n");
    let abandoned = shallow.join(format!(".git/caribou-index-{}", u32::MAX));
    write(&abandoned, "");
    git(&shallow, &["submodule", "--quiet", "add", &from, "lib"]);
    write(shallow.join("lib/part/file"), "newer\n");
    pool.prints(&shallow, "cat lib/part/file", "newer\n");
    assert!(!abandoned.exists());

    git(&folder, &["checkout", "--", "secret"]);
    git(&folder, &["sparse-checkout", "set", "--no-cone", "/part/"]);
    assert!(!folder.join("secret").exists());
    pool.prints(&folder.join("part"), "cat file", "new\n");

    assert_eq!(result(pool.command(&["status"]).arg(odd)).0, 125);
}

#[test]
fn files_that_git_converts_arrive_and_return_as_they_are() {
    let pool = Pool::start();
    let (folder, other) = (pool.project(), pool.dir.join("other"));
    git(&pool.dir, &["init", "--quiet", "other"]);
    let wide: Vec<u8> = "\u{feff}one\n"
        .encode_utf16()
        .flat_map(u16::to_le_bytes)
        .collect();
    let files: [(&str, &str, &[u8]); 5] = [
        ("large", "filter=lfs -text", b"large\r\n\0file\n"),
        ("crlf", "text eol=crlf", b"one\r\ntwo\r\n"),
        ("auto", "text=auto", b"one\ntwo\n"),
        ("ident", "ident", b"$Id$\n"),
        ("wide", "text working-tree-encoding=UTF-16LE-BOM", &wide),
    ];
    let filter = |place: &Path, key: &str, value: &str| {
        git(place, &["config", &format!("filter.lfs.{key}"), value]);
    };
    for place in [&other, &folder] {
        filter(place, "clean", "tr a-y b-z");
        filter(place, "smudge", "tr b-z a-y");
        let lines = files.map(|(name, how, _)| format!("{name} {how}\n"));
        write(place.join(".gitattributes"), &lines.concat());
        for (name, _, content) in files {
            std::fs::write(place.join(name), content).unwrap();
        }
        git(place, &["add", "--all"]);
        git(place, &["commit", "--quiet", "-m", "second"]);
    }
    let from = format!("file://{}", other.display());
    git(&folder, &["submodule", "--quiet", "add", &from, "lib"]);
    for (name, _, _) in files {
        std::fs::remove_file(folder.join(name)).unwrap();
        git(&folder, &["checkout", "--", name]);
        std::fs::copy(folder.join(name), folder.join("lib").join(name)).unwrap();
        let newer_than_any_index = SystemTime::now() + Duration::from_secs(3600);
        let file = std::fs::File::open(folder.join(name)).unwrap();
        file.set_modified(newer_than_any_index).unwrap();
    }
    for place in [&folder, &folder.join("lib")] {
        for key in ["process", "clean", "smudge"] {
            filter(place, key, "false");
        }
        filter(place, "required", "true");
    }
    let script = "mkdir made; cp -r .gitattributes large crlf auto ident wide lib made";
    let (code, _, said) = pool.run_script(&folder, "made", script);
    assert_eq!(code, 0, "{said}");
    for (name, _, _) in files {
        let here = std::fs::read(folder.join(name)).unwrap();
        for place in ["made", "made/lib"] {
            let back = std::fs::read(folder.join(place).join(name)).unwrap();
            assert!(back == here, "{place}/{name}");
        }
    }
}

#[test]
fn a_command_that_reopens_its_output_loses_none() {
    let pool = Pool::start();
    let script =
        "echo one; sleep 1; echo two > /dev/stderr; echo three | tee /dev/stderr; echo four";
    pool.prints(&pool.dir, script, "one\ntwo\nthree\nthree\nfour\n");
}

#[test]
fn a_copy_that_cannot_be_cleaned_does_not_stop_the_next_job() {
    let pool = Pool::start();
    let folder = pool.project();
    let empty = pool.dir.join("empty");
    std::fs::create_dir(&empty).unwrap();
    for place in [&folder, &empty] {
        let lock = "mkdir -p left/deep; echo > left/deep/file; chmod 555 left/deep left .";
        pool.prints(place, lock, "");
        assert_eq!(pool.run_in(place, &["--", "test", "!", "-e", "left"]).0, 0);
    }
    let lock = "mkdir cache; echo > cache/file; chmod 555 cache";
    pool.prints(&folder, lock, "");
    let setup = json!({"scripts": [{"command": "true", "runOnWorktreeCreate": true}]});
    write(folder.join("t3.json"), &setup.to_string());
    assert_eq!(
        pool.run_in(&folder, &["--", "test", "!", "-e", "cache"]).0,
        0
    );
    pool.prints(&folder, "touch cache", "");
    let args = ["--resume", "cache/save", "--", "echo", "fine"];
    assert_eq!(pool.run_in(&folder, &args).0, 0);
    pool.wait("trash to be deleted", |p| {
        std::fs::read_dir(p.kept(0, "trash")).is_ok_and(|mut d| d.next().is_none())
    });
}

#[test]
fn an_attempt_that_cannot_finish_says_why() {
    let pool = Pool::start();
    let broken = "case \"$*\" in *' fetch '*) echo broken on purpose >&2;
        head -c 2000000 /dev/zero | tr '\\0' '\\n' >&2; echo end >&2; exit 1; esac";
    pool.fake("git", &format!("{broken}; exec /usr/bin/git \"$@\""));
    let job = pool.submit_from("", &pool.project(), &["--", "true"]);
    let shown = pool.wait_for(job, "waiting to try again");
    let why = ": could not finish: git fetch: broken on purpose";
    assert!(shown.contains(why), "{shown}");
}

#[test]
fn a_crash_and_a_command_that_cannot_start_have_the_exit_codes_of_a_shell() {
    let pool = Pool::start();
    let folder = pool.project();
    write(folder.join("plain"), "");
    for (command, expected) in [
        (&["sh", "-c", "kill -SEGV $$"][..], 139),
        (&["./plain"], 126),
        (&["no-such-command"], 127),
    ] {
        let (code, shown, said) = pool.run_in(&folder, &[&["--"], command].concat());
        assert_eq!(code, expected, "{command:?}: {shown}{said}");
    }
}

#[test]
fn a_command_whose_results_cannot_be_sent_is_still_finished() {
    let pool = Pool::start();
    let folder = pool.project();
    let ran = pool.dir.join("ran");
    for (path, script, says, unsent) in [
        (
            "link/x",
            "mkdir real; echo > real/x; ln -s real link",
            "link is a link",
            125,
        ),
        (
            "lib",
            "git init -q lib; cd lib; git -c user.name=a -c user.email=a commit -q --allow-empty -m a; echo > a",
            "stays on",
            125,
        ),
        ("none", "mkdir none", "empty", 0),
        ("never", "true", "did not make it", 0),
    ] {
        for (own, expected) in [(3, 3), (0, unsent)] {
            write(&ran, "");
            let script = format!("echo >> {}; {script}; exit {own}", ran.display());
            let (code, shown, said) = pool.run_script(&folder, path, &script);
            assert_eq!((code, lines(&ran)), (expected, 1), "{path}: {shown}{said}");
            assert!(shown.contains(says), "{path}: {shown}");
            assert!(!said.contains("brought back"), "{path}: {said}");
        }
    }
}

#[test]
fn files_that_a_linked_folder_leads_to_are_left_alone() {
    let pool = Pool::start();
    let folder = pool.project();
    let far = pool.dir.join("far");
    std::fs::create_dir_all(far.join("work")).unwrap();
    write(far.join("work/notes"), "");
    let link = format!("ln -s {} made", far.display());
    pool.prints(&folder, &link, "");
    for flag in ["--out", "--resume"] {
        let (_, shown, _) = pool.run_in(&folder, &[flag, "made/work", "--", "true"]);
        assert!(shown.contains("made is a link"), "{shown}");
        assert!(far.join("work/notes").exists(), "{flag}");
    }
    std::os::unix::fs::symlink(&far, folder.join("made")).unwrap();
    let (code, _, said) = pool.run_script(&folder, "made/work", "true");
    assert!(code == 125 && said.contains("made is a link"), "{said}");
}

#[test]
fn results_never_replace_a_link_or_a_folder_with_something_else() {
    let pool = Pool::start();
    let folder = pool.project();
    let script = "mkdir made; echo > made/new";
    let args = ["--out", "made/new", "--", "sh", "-c", script];
    let job = pool.submit_from("", &folder, &args);
    std::os::unix::fs::symlink(&pool.dir, folder.join("made")).unwrap();
    let mut attach = pool.command(&["attach", &job.to_string()]);
    let (code, _, said) = result(attach.current_dir(&folder));
    assert_eq!(code, 125, "{said}");
    assert!(folder.join("made").is_symlink());

    let cache = folder.join("cache");
    std::fs::remove_file(&cache).unwrap();
    std::fs::create_dir_all(cache.join("deep")).unwrap();
    write(cache.join("deep/notes"), "");
    let (code, _, said) = pool.run_script(&folder, "cache", "rm -rf cache; echo > cache");
    assert_eq!(code, 125, "{said}");
    assert!(cache.join("deep/notes").exists());

    std::fs::remove_dir_all(&cache).unwrap();
    let (code, _, said) = result(
        pool.command(&["attach", &pool.last_job().to_string()])
            .current_dir(&folder),
    );
    assert_eq!(code, 0, "{said}");
    assert!(cache.is_file());
}

#[test]
fn results_of_a_deleted_worktree_arrive_at_the_top_of_another() {
    let pool = Pool::start();
    let (folder, gone) = (pool.project(), pool.dir.join("gone"));
    git(&folder, &["worktree", "add", "--quiet", "../gone"]);
    let args = ["--out", "made", "--", "sh", "-c", "echo > made"];
    let job = pool.submit_from("", &gone, &args);
    pool.wait_for(job, "completed");
    std::fs::remove_dir_all(&gone).unwrap();
    let mut attach = pool.command(&["attach", &job.to_string()]);
    assert_eq!(result(attach.current_dir(folder.join("part"))).0, 0);
    assert!(folder.join("made").exists());
}

#[test]
fn a_worker_that_cannot_see_its_jobs_stops_them_all() {
    let pool = Pool::coordinator(&[json!({})], 30);
    pool.fake(
        "systemctl",
        "[ -e DIR/broken ] && exit 1\nPATH=${PATH#*:} exec systemctl \"$@\"",
    );
    pool.worker(0);
    let job = pool.submit(&["--", "sleep", "600"]);
    pool.wait_for_start();
    write(pool.dir.join("broken"), "");
    pool.cancel(job);
    pool.wait("it to stop", |p| p.units().is_empty());
}

#[test]
fn submodules_and_large_files_arrive_whole() {
    let pool = Pool::start();
    let library = pool.project();
    let folder = pool.dir.join("app");
    git(&pool.dir, &["init", "--quiet", "app"]);
    let from = library.display().to_string();
    git(&folder, &["submodule", "--quiet", "add", &from, "lib"]);
    write(
        folder.join(".gitattributes"),
        "*.bin filter=lfs diff=lfs merge=lfs -text\n",
    );
    write(folder.join("old.bin"), "old\n");
    let old = std::fs::File::options()
        .append(true)
        .open(folder.join("old.bin"));
    let hour_ago = SystemTime::now() - Duration::from_secs(3600);
    old.unwrap().set_modified(hour_ago).unwrap();
    git(&folder, &["lfs", "install", "--local"]);
    git(&folder, &["add", "--all"]);
    git(&folder, &["commit", "--quiet", "-m", "first"]);
    write(folder.join("new.bin"), "new\n");
    write(folder.join("lib/part/file"), "changed\n");
    write(folder.join("lib/added"), "added\n");
    let script =
        "cat old.bin new.bin lib/part/file lib/added; test ! -e lib/cache && echo made > lib/made";
    for _ in 0..2 {
        write(folder.join("lib/cache"), "");
        let (_, printed, said) = pool.run_script(&folder, "lib/made", script);
        assert_eq!(printed, "old\nnew\nchanged\nadded\n", "{said}");
        assert_eq!(read(folder.join("lib/made")), "made\n");
    }
    git(&folder, &["clone", "--quiet", &from, "own"]);
    write(folder.join(".gitignore"), "own\n");
    write(folder.join("lib/cache"), "sent\n");
    let args = ["--in", "lib/cache", "--in", "own", "--"];
    let args = [&args[..], &["cat", "lib/cache", "own/part/file"]].concat();
    let (_, printed, said) = pool.run_in(&folder, &args);
    assert_eq!(printed, "sent\nold\n", "{said}");
    assert_eq!(git(&folder, &["diff", "--cached"]), "", "the index changed");
}

#[test]
fn a_command_run_from_a_git_hook_gets_the_same_code() {
    let pool = Pool::start();
    let folder = pool.project();
    let tree = pool.dir.join("tree");
    git(&folder, &["worktree", "add", "--quiet", "../tree"]);
    let script = format!(
        "cd part; exec {} run -- sh -c 'cat file; ls ..'",
        env!("CARGO_BIN_EXE_caribou")
    );
    let hook = pool.fake("pre-commit", &script);
    std::fs::rename(hook, folder.join(".git/hooks/pre-commit")).unwrap();
    let mut commit = Command::new("git");
    commit.args(["-c", "user.name=a", "-c", "user.email=a", "commit"]);
    commit.args(["--quiet", "--allow-empty", "-m", "second"]);
    commit.env("CARIBOU_SETTINGS", pool.dir.join("settings.json"));
    let (code, _, said) = result(commit.current_dir(&tree));
    assert!(code == 0 && said.contains("old\ngone\npart\n"), "{said}");
}

#[test]
fn a_save_that_was_cut_off_is_not_kept() {
    let pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 1);
    let job = pool.submit(&["--", "true"]);
    for (sent, kept) in [("cut", Value::Null), ("whole", 5.into())] {
        pool.save(0, job, sent);
        let loaded = pool.send(&json!({"do": "load", "job": job}));
        assert_eq!(loaded["bytes"], kept, "{sent}");
    }
}

#[test]
fn long_commands_run_and_one_that_is_too_long_is_refused() {
    let pool = Pool::with(json!({"cores": 3}));
    let word = "x".repeat(100_000);
    let long = |words| {
        [
            &["--", "sh", "-c", "sleep 1"],
            &vec![word.as_str(); words][..],
        ]
        .concat()
    };
    let jobs = [(); 3].map(|()| pool.submit(&long(4)));
    assert!(pool.run(&["status"]).0, "status cannot show them");
    for job in jobs {
        pool.wait_for(job, "completed");
    }
    let mut refused = pool.command(&[&["submit"], &long(12)[..]].concat());
    let mut refused = refused.stderr(Stdio::null()).spawn().unwrap();
    sleep(1000);
    let ended = refused.try_wait().unwrap();
    let _ = refused.kill();
    assert_eq!(ended.and_then(|e| e.code()), Some(125), "it asks for ever");
}

#[test]
fn a_kernel_from_another_version_is_refused() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.kill_coordinator();
    let database = pool.dir.join("data/caribou.db");
    std::fs::remove_file(&database).unwrap();
    let changed = pool.fake(
        "kernel",
        "read -r line; echo '{\"source\": \"other rules\"}'",
    );
    pool.set("kernel", changed.to_str().into());
    let (code, _, said) = result(&mut pool.command(&["coordinator", "here"]));
    assert!(code == 125 && said.contains("another version"), "{said}");
    assert!(!database.exists(), "it was opened, and maybe upgraded");
}

#[test]
fn a_machine_keeps_memory_for_its_system() {
    let pool = Pool::coordinator(&[json!({})], 30);
    pool.set("ram_reserve_mb", 1000.into());
    pool.worker(0);
    let memory = read("/proc/meminfo");
    let total: i64 = memory.split_whitespace().nth(1).unwrap().parse().unwrap();
    let lent =
        "SELECT json_extract(value, '$.cap.ram_mb') FROM state, json_each(state.json, '$.nodes')";
    assert_eq!(pool.query::<i64>(lent), total / 1024 - 1000);
}

#[test]
fn the_coordinator_waits_until_the_clock_is_set() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.kill_coordinator();
    pool.fake("timedatectl", "test ! -e DIR/set || echo yes");
    let hidden = "mount -t tmpfs none /run/systemd && exec \"$0\" coordinator here";
    let mut command = Command::new("unshare");
    command.args(["--user", "--map-root-user", "--mount", "sh", "-c", hidden]);
    command.arg(env!("CARGO_BIN_EXE_caribou"));
    let own = pool.command(&[]);
    command.envs(
        own.get_envs()
            .filter_map(|(name, value)| Some((name, value?))),
    );
    pool.coordinator = Some(command.stdout(Stdio::null()).spawn().unwrap());
    sleep(1500);
    assert!(!pool.run(&["status"]).0, "it did not wait");
    write(pool.dir.join("set"), "");
    pool.wait("start", |p| p.run(&["status"]).0);
}

#[test]
fn a_mistake_in_the_settings_fails_no_job_of_a_running_worker() {
    let pool = Pool::start();
    write(pool.dir.join("settings.json"), "{");
    let submit = json!({"do": "submit", "command": ["true"], "submitter": "a", "project": "p",
        "request": "r", "needs": {}, "source": null});
    pool.send(&submit);
    pool.wait("end", |p| p.count("outcome = 'completed'") == 1);
}

#[test]
fn one_machine_needs_no_settings() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.kill_coordinator();
    let own = pool.dir.join("bin/caribou");
    std::fs::copy(env!("CARGO_BIN_EXE_caribou"), &own).unwrap();
    std::os::unix::fs::symlink(KERNEL, pool.dir.join("bin/cariboukernel")).unwrap();
    let caribou = |args: &[&str]| {
        let mut caribou = Command::new(&own);
        caribou.args(args).env_remove("CARIBOU_SETTINGS");
        caribou.env("HOME", &pool.dir);
        caribou
    };
    let (_, _, said) = result(&mut caribou(&["status"]));
    assert!(said.is_empty() || said.contains("127.0.0.1:7171"), "{said}");
    let settings = pool.dir.join(".config/caribou/settings.json");
    std::fs::create_dir_all(settings.parent().unwrap()).unwrap();
    let listen = json!({"listen": format!("127.0.0.1:{}", pool.port)});
    write(&settings, &listen.to_string());
    let mut coordinator = caribou(&["coordinator", "here"]).spawn().unwrap();
    pool.wait("start", |_| result(&mut caribou(&["status"])).0 == 0);
    coordinator.kill().unwrap();
    coordinator.wait().unwrap();
    assert!(pool.dir.join(".local/share/caribou/caribou.db").exists());
}

#[test]
fn a_mistake_in_the_arguments_is_named_and_sends_nothing() {
    let pool = Pool::coordinator(&[], 1);
    let dashed = pool.name(0) + "-";
    let mut nowhere = pool.command(&["status"]);
    let (_, _, said) = result(nowhere.env("CARIBOU_SETTINGS", "/nowhere"));
    assert!(said.contains("/nowhere: "), "{said}");
    for (args, says) in [
        (&["statsu"][..], "'status'"),
        (&["run", "cargo", "test"], "-- <COMMAND>"),
        (&["run", "--cpus", "4", "--", "true"], "'--cpus'"),
        (&["run", "--"], "<COMMAND>"),
        (&["attach", "1", "2"], "'2'"),
        (&["cancel", "999"], "no such job"),
        (&["worker", &dashed], "lowercase letters"),
    ] {
        let (code, shown, said) = result(&mut pool.command(args));
        assert!(
            code == 125 && shown.is_empty() && said.contains(says),
            "{said}"
        );
    }
    let (code, shown, _) = result(&mut pool.command(&["run", "--help"]));
    assert!(code == 0 && shown.contains("--ram-mb"), "{shown}");
    assert_eq!(pool.count("true"), 0);
}

#[test]
fn a_wrong_job_number_does_not_stop_the_others_from_being_cancelled() {
    let pool = Pool::coordinator(&[], 1);
    let job = pool.submit(&["--", "true"]);
    let waits = pool.status(job);
    assert!(waits.contains("no machine has joined"), "{waits}");
    let (code, _, said) = result(&mut pool.command(&["cancel", "999", &job.to_string()]));
    assert!(
        code == 125 && said.contains("job 999: no such job"),
        "{said}"
    );
    pool.wait_for(job, "cancelled");
}

#[test]
fn a_failed_setup_is_reported_and_tried_again() {
    let pool = Pool::start();
    let folder = pool.project();
    let setup = |command: &str| {
        let config = json!({"scripts": [{"command": command, "runOnWorktreeCreate": true}]});
        write(folder.join("t3.json"), &config.to_string());
    };
    setup("exit 5");
    let (code, shown, _) = pool.run_in(&folder, &["--", "echo", "ran"]);
    assert_eq!(code, 125, "a failed setup looks like a failed command");
    assert!(shown.contains("the setup script in t3.json failed") && !shown.contains("ran\n"));
    let unknown = ["--no-such-option", "1", "--", "true"];
    assert_eq!(pool.run_in(&folder, &unknown).0, 125);
    setup("echo ready; echo > cache");
    pool.prints(&folder, "echo ran", "ready\nran\n");
    pool.prints(&folder, "echo ran", "ran\n");
    let changed = "test ! -e cache && echo changed";
    setup(changed);
    pool.prints(&folder, "echo ran", "changed\nran\n");
    setup("exit 5");
    assert_eq!(pool.run_in(&folder, &["--", "true"]).0, 125);
    setup(changed);
    pool.prints(&folder, "echo ran", "changed\nran\n");
}

#[test]
fn results_never_replace_what_was_edited_while_the_job_ran() {
    let pool = Pool::start();
    let folder = pool.project();
    for (exit, refused) in [(0, 125), (3, 3)] {
        write(folder.join("part/file"), "new\n");
        let script = format!("sleep 1; echo formatted >> part/file; echo > made; exit {exit}");
        let out = ["--out", "part/file", "--out", "made"];
        let args = [&out[..], &["--", "sh", "-c", &script]].concat();
        let job = pool.submit_from("", &folder, &args);
        write(folder.join("part/file"), "edited\n");
        write(folder.join("made"), "from an earlier job");
        let attach = || {
            let mut command = pool.command(&["attach", &job.to_string()]);
            result(command.current_dir(&folder))
        };
        let (code, _, said) = attach();
        assert!(
            code == refused && said.contains("part/file has changed here"),
            "{said}"
        );
        assert!(said.contains(&format!(" s, exit code {exit}\n")), "{said}");
        assert!(
            said.contains(&format!("\ncaribou: exit code {refused}, ")),
            "{said}"
        );
        assert_eq!(read(folder.join("part/file")), "edited\n");
        std::fs::remove_file(folder.join("part/file")).unwrap();
        assert_eq!(attach().0, exit);
        assert_eq!(read(folder.join("part/file")), "new\nformatted\n");
        assert_eq!(read(folder.join("made")), "\n");
        write(folder.join("made"), "worked on\n");
        let (code, _, said) = attach();
        assert!(
            code == exit && said.contains("were brought back before"),
            "{said}"
        );
        assert_eq!(read(folder.join("made")), "worked on\n");
        std::fs::remove_file(folder.join("made")).unwrap();
        std::fs::remove_file(folder.join("part/file")).unwrap();
        assert_eq!(attach().0, exit);
        assert_eq!(read(folder.join("part/file")), "new\nformatted\n");
    }
}

#[test]
fn jobs_at_the_same_time_never_share_a_copy_and_each_worktree_gets_its_own_again() {
    let pool = Pool::with(json!({"cores": 2}));
    let folders = [pool.project(), pool.dir.join("other")];
    git(&folders[0], &["worktree", "add", "--quiet", "../other"]);
    let script = "test ! -e cache; echo $?; touch cache; sleep 2; pwd";
    let run = |folder: &PathBuf| pool.run_in(folder, &["--", "sh", "-c", script]).1;
    let [first, second] = std::thread::scope(|s| {
        let both = folders.each_ref().map(|folder| s.spawn(|| run(folder)));
        both.map(|one| one.join().unwrap())
    });
    assert!(first.starts_with("0\n") && second.starts_with("0\n") && first != second);
    assert_eq!(run(&folders[0]), first.replacen('0', "1", 1));
    assert_eq!(run(&folders[1]), second.replacen('0', "1", 1));
}

#[test]
fn a_job_outlives_whoever_follows_it() {
    let mut pool = Pool::start();
    let folder = pool.project();
    let made = folder.join("made");
    let script = "echo one; sleep 2; echo two; echo result > made";
    let mut run = pool.command(&["run", "--out", "made", "--", "sh", "-c", script]);
    let run = run.current_dir(&folder).stdout(Stdio::piped());
    let mut run = run.spawn().unwrap();
    let mut line = String::new();
    let mut shown = BufReader::new(run.stdout.take().unwrap());
    shown.read_line(&mut line).unwrap();
    assert_eq!(line, "one\n");
    run.kill().unwrap();
    run.wait().unwrap();
    let job = pool.last_job();
    let waits = "completed, results wait for caribou attach";
    pool.wait_for(job, waits);
    assert!(!made.exists());

    pool.kill_coordinator();
    let again = ["attach", &job.to_string()];
    let mut attach = pool.command(&again);
    let attach = attach.stdout(Stdio::piped()).spawn().unwrap();
    sleep(300);
    pool.restart_coordinator();
    let out = attach.wait_with_output().unwrap();
    assert!(out.status.success() && out.stdout == b"one\ntwo\n");
    assert_eq!(read(&made), "result\n");
    assert!(!pool.status(job).contains(waits));

    write(&made, "edited since");
    assert!(pool.run(&again).0);
    assert_eq!(read(&made), "edited since");
}

#[test]
fn only_the_attempt_that_finished_gives_results() {
    let pool = Pool::start();
    let folder = pool.project();
    let script = "printf $CARIBOU_ATTEMPT | tee made; test $CARIBOU_ATTEMPT = 1 || kill -KILL $$";
    let (code, shown, said) = pool.run_script(&folder, "made", script);
    assert_eq!((code, shown.as_str()), (0, "01"), "{said}");
    let killed = format!("\n\ncaribou: attempt 0 on {}: killed after ", pool.name(0));
    assert!(said.contains(&killed), "{said}");
    assert_eq!(said.matches("\n\ncaribou: ").count(), 2, "{said}");
    assert_eq!(read(folder.join("made")), "1");
}

#[test]
fn a_change_made_just_after_git_looked_is_sent() {
    let pool = Pool::start();
    let folder = pool.project();
    write(folder.join("part/file"), "old");
    git(&folder, &["add", "--all"]);
    write(folder.join("part/file"), "new");
    sleep(1100);
    pool.prints(&folder, "cat part/file", "new");
}

const STEPS: &str = "n=$(cat state{part}/step 2>/dev/null || echo 0); echo began at $n; \
    if [ $n = 0 ]; then mkdir state{part}; cd state{part}; echo 7 > new; mv new step; sleep 60; fi";

#[test]
fn a_lost_job_continues_from_the_progress_it_saved() {
    let mut pool = Pool::coordinator(&[json!({}), json!({})], 30);
    pool.worker(0);
    let folder = pool.project();
    write(folder.join(".gitignore"), "made\nstate1\n");
    let args = ["--parts", "1", "--resume", "state{part}"];
    let args = [&args[..], &["--", "sh", "-c", STEPS]].concat();
    let submit = |pool: &Pool| pool.submit_from("", &folder, &args);
    let job = submit(&pool);
    pool.wait("a save", |p| p.status(job).contains("progress saved"));

    pool.restart_with(json!({}));
    pool.stop_worker(0);
    pool.worker(1);
    let join = |joins: &Value| {
        let capacity = json!({"cores": 1, "ram_mb": 100, "local": 1});
        let join = json!({"joins": joins, "mode": "ownerBusy", "capacity": capacity, "speed": 1});
        pool.tell("join", 0, join)
    };
    join(&join(&json!(0))["joins"]);
    let late = pool.save(0, job, "later");
    assert!(late.contains("this attempt was given up"), "{late}");

    let end = pool.wait_for(job, "completed");
    assert!(end.contains("began at 7"), "{end}");
    assert!(end.contains(": completed, exit code 0"), "{end}");
    let left = std::fs::read_dir(pool.dir.join("data/job-output")).unwrap();
    assert!(
        left.flatten()
            .all(|f| f.path().extension().unwrap() == "log")
    );

    let next = submit(&pool);
    pool.wait("a fresh start", |p| p.status(next).contains("began at 0"));
}

#[test]
fn a_result_that_is_too_large_stays_where_it_was_made() {
    let pool = Pool::start();
    let folder = pool.project();
    let make = "head -c 2000000 /dev/zero > made";
    let (code, shown, _) = pool.run_script(&folder, "made", make);
    assert!(code == 125 && !folder.join("made").exists(), "{shown}");
    let kept = Path::new(shown.trim().rsplit(' ').next().unwrap());
    assert_eq!(kept.join("made").metadata().unwrap().len(), 2000000);
    let old = ["-d", "31 days ago", kept.to_str().unwrap()];
    result(Command::new("touch").args(old));
    pool.wait("deleted", |_| !kept.exists());
}

#[test]
fn every_attempt_is_measured_and_logged() {
    let pool = Pool::start();
    let script = "test $CARIBOU_ATTEMPT = 1 || kill -KILL $$
        exec python3 -c 'import time; x = b\"1\" * (40 << 20); time.sleep(1)'";
    let job = pool.submit_script(script);
    pool.wait_for(job, "completed");
    assert!(!pool.run(&["status"]).1.contains("exec python3"));
    let log = "SELECT json_group_array(json_array(how, exit, name, run_ms, peak_mb, cpu_ms,
        ended - placed, ram_mb)) FROM attempts JOIN nodes ON id = machine";
    let log: Value = serde_json::from_str(&pool.query::<String>(log)).unwrap();
    let measured = |attempt: usize, column: usize| log[attempt][column].as_u64().unwrap();
    assert!(log[0][0] == "killed" && log[0][1].is_null(), "{log}");
    assert!(log[1][0] == "completed" && log[1][1] == 0, "{log}");
    assert_eq!(log[1][2], pool.name(0));
    assert!(
        measured(0, 3) < 1000 && (1000..3000).contains(&measured(1, 3)),
        "{log}"
    );
    assert!((40..64).contains(&measured(1, 4)), "{log}");
    assert!(measured(1, 5) > 0, "{log}");
    assert!(measured(1, 6) >= measured(1, 3), "{log}");
    assert_eq!(measured(1, 7), 64, "what it booked");
    let shown = pool.run(&["status", &job.to_string(), "--json"]).1;
    let shown: Value = serde_json::from_str(&shown).unwrap();
    let attempts = &shown["jobs"][0]["attempts"];
    assert!(attempts[0]["how"] == "killed" && attempts[1]["peak_mb"] == log[1][4]);
}

#[test]
fn an_attempt_that_cannot_start_does_not_end_the_worker() {
    let pool = Pool::with(json!({"cores": 2}));
    let running = pool.submit_script("echo started; sleep 3");
    pool.wait("start", |p| p.status(running).contains("tail: started"));
    let (copies, aside) = (pool.kept(0, "copies"), pool.kept(0, "aside"));
    std::fs::rename(&copies, &aside).unwrap();
    write(&copies, "");
    let job = pool.submit(&["--", "true"]);
    assert!(pool.wait_for(job, "gave up").contains("could not start"));
    std::fs::remove_file(&copies).unwrap();
    std::fs::rename(&aside, &copies).unwrap();
    pool.wait_for_first_try(running);
}

#[test]
fn unused_copies_and_sent_code_are_deleted() {
    let mut pool = Pool::coordinator(&[json!({})], 30);
    pool.set("keep_unused_copies_days", 0.into());
    pool.set("keep_results_days", 0.into());
    pool.worker(0);
    let folder = pool.project();
    pool.prints(&folder, "true", "");
    pool.wait("deleted", |p| {
        std::fs::read_dir(p.kept(0, "copies")).unwrap().count() == 0
    });
    let store = pool.dir.join("data/code.git");
    let kept = |pool: &mut Pool| {
        sleep(1000);
        pool.kill_coordinator();
        write(
            store.join("packed-refs.lock"),
            "left by a Git that was killed",
        );
        pool.restart_coordinator();
        pool.wait("restart", |p| p.run(&["status"]).0);
        ["refs/code", "refs/results"]
            .map(|kind| git(&store, &["for-each-ref", kind]).lines().count())
    };
    assert_eq!(kept(&mut pool), [0, 0]);
    let args = ["--out", "made", "--", "sh", "-c", "echo; echo > made"];
    let attach = |pool: &Pool, job: i64| {
        let mut attach = pool.command(&["attach", &job.to_string()]);
        result(attach.current_dir(&folder))
    };
    let ended = pool.submit_from("", &folder, &args);
    pool.wait_for(ended, "completed");
    git(&folder, &["prune", "--expire=now"]);
    let (code, _, said) = attach(&pool, ended);
    assert_eq!(code, 0, "{said}");
    let ended = pool.submit_from("", &folder, &args);
    pool.wait_for(ended, "completed");
    assert!(pool.output(ended).exists());
    write(folder.join("part/later"), "");
    pool.submit_from("", &folder, &["--in", "/no/such/path", "--", "true"]);
    assert_eq!(kept(&mut pool), [1, 0], "a job that waits still needs it");
    assert!(!pool.output(ended).exists());
    let (code, _, said) = attach(&pool, ended);
    assert!(code == 125 && said.contains("results"), "{said}");
}

#[test]
fn only_what_is_still_needed_must_fit_on_the_disk_twice() {
    let mut pool = Pool::coordinator(&[], 30);
    pool.fake("df", "echo Avail; echo 5");
    let store = pool.dir.join("data/code.git");
    let noise = pool.dir.join("noise");
    let mut sh = Command::new("sh");
    result(
        sh.args(["-c", "head -c 8000000 /dev/urandom > noise"])
            .current_dir(&pool.dir),
    );
    let blob = git(&store, &["hash-object", "-w", noise.to_str().unwrap()]);
    let told = |p: &Pool| p.run(&["status"]).1.contains("it needs 8 MB of free disk");
    git(&store, &["update-ref", "refs/results/needed", blob.trim()]);
    pool.restart_with(json!({"disk_reserve_mb": 1}));
    pool.wait("a note", told);
    git(&store, &["update-ref", "-d", "refs/results/needed"]);
    pool.restart_with(json!({}));
    pool.wait("the clean-up", |_| {
        git(&store, &["count-objects", "-v"]).contains("in-pack: 1")
    });
    assert!(!told(&pool));
}

#[test]
fn results_do_not_stay_in_git() {
    let mut pool = Pool::coordinator(&[json!({})], 30);
    pool.set("keep_results_days", 0.into());
    pool.worker(0);
    let folder = pool.project();
    let draft = folder.join("draft");
    write(&draft, "first");
    assert_eq!(pool.run_script(&folder, "made", "date +%N > made").0, 0);
    let made = folder.join("made");
    let name = |file: &Path| git(&folder, &["hash-object", file.to_str().unwrap()]);
    let has = |place: &Path, name: &str| {
        let mut look = Command::new("git");
        look.arg("-C")
            .arg(place)
            .args(["cat-file", "-e", name.trim()]);
        result(&mut look).0 == 0
    };
    let copy = pool.kept(0, "copies/0/code");
    assert_eq!(
        [&folder, &copy].map(|place| has(place, &name(&made))),
        [false, true]
    );
    let mut left = std::fs::read_dir(folder.join(".git")).unwrap().flatten();
    assert!(!left.any(|e| e.file_name().to_str().unwrap().contains("caribou")));

    let store = pool.dir.join("data/code.git");
    let (first, old_draft) = (name(&made), name(&draft));
    assert!(has(&copy, &old_draft));
    write(&draft, "second");
    git(&store, &["repack", "-a", "-d", "--quiet"]);
    let old = "-type f -exec touch -d 2days-ago {} +";
    for place in [&store, &copy.join(".git")] {
        let mut find = Command::new("find");
        result(find.arg(place.join("objects")).args(old.split(' ')));
    }
    let mut marker = Command::new("touch");
    result(
        marker
            .args(["-d", "2 days ago"])
            .arg(copy.join(".git/caribou-pruned")),
    );
    assert_eq!(pool.run_script(&folder, "made", "date +%N > made").0, 0);
    assert_eq!(
        [&first, &old_draft, &name(&made)].map(|name| has(&copy, name)),
        [false, false, true]
    );
    sleep(1000);
    pool.restart_with(json!({}));
    pool.wait("deleted", |_| !has(&store, &first));
    assert!(has(&store, &name(&made)), "it may still be arriving");
}

#[test]
fn the_event_log_keeps_only_the_newest_events() {
    let pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 1);
    let large = json!(vec![(i64::MAX, 0); 40_000]);
    for _ in 0..24 {
        pool.beat(0, large.clone());
    }
    let kept = "SELECT sum(length(event)) - (SELECT length(event) FROM events ORDER BY id LIMIT 1)
        FROM events";
    let kept: i64 = pool.query(kept);
    assert!((8 << 20..=16 << 20).contains(&kept), "{kept}");
    let newest = "SELECT (SELECT max(id) FROM events) = (SELECT last_event FROM state)";
    assert!(pool.query::<bool>(newest));
}

#[test]
fn a_file_that_the_store_has_is_not_sent_again() {
    let pool = Pool::coordinator(&[], 30);
    let (folder, store) = (pool.project(), pool.dir.join("data/code.git"));
    git(&store, &["config", "receive.unpackLimit", "1"]);
    let sent = |file: &str| {
        write(folder.join(file), file);
        pool.submit_from("", &folder, &["--", "true"]);
        let counted = git(&store, &["count-objects", "--verbose"]);
        let packed = counted.lines().find_map(|l| l.strip_prefix("in-pack: "));
        packed.unwrap().parse::<u32>().unwrap()
    };
    let before = sent("new");
    assert_eq!(
        sent("newer") - before,
        3,
        "the commit, its tree and one file"
    );
}

#[test]
fn commands_started_together_do_not_wait_for_each_other() {
    let pool = Pool::coordinator(&[], 30);
    let folder = pool.project();
    let submit = || pool.submit_from("", &folder, &["--", "true"]);
    std::thread::scope(|s| (0..8).for_each(|_| drop(s.spawn(submit))));
    let sent = "SELECT count(DISTINCT source ->> 'commit') FROM jobs";
    assert_eq!(pool.query::<i64>(sent), 8);
}

#[test]
fn a_fetch_from_the_store_is_told_only_what_it_asks_for() {
    let pool = Pool::coordinator(&[], 30);
    let store = format!("ext::{} git %s", env!("CARGO_BIN_EXE_caribou"));
    let trace = pool.dir.join("packets");
    let mut listed = Command::new("git");
    listed.args(["-c", "protocol.ext.allow=always", "ls-remote", &store]);
    listed.env("GIT_TRACE_PACKET", &trace);
    let (code, _, said) = result(listed.env("CARIBOU_SETTINGS", pool.dir.join("settings.json")));
    assert_eq!(code, 0, "{said}");
    assert!(read(trace).contains("version 2"), "every ref was listed");
}

#[test]
fn no_two_edits_of_a_file_are_written_in_the_same_second() {
    let pool = Pool::start();
    let folder = pool.project();
    let written = |edit: &str| {
        write(folder.join("part/file"), edit);
        pool.run_in(&folder, &["--", "stat", "-c", "%Y", "part/file"])
            .1
    };
    let seconds = ["1", "2", "3", "4"].map(written);
    assert!(seconds.windows(2).all(|two| two[0] < two[1]), "{seconds:?}");
}

#[test]
fn results_hold_nothing_from_an_earlier_job() {
    let pool = Pool::start();
    let folder = pool.project();
    let first = "mkdir made; echo > made/a; echo > cache";
    assert_eq!(pool.run_script(&folder, "made", first).0, 0);
    std::fs::remove_dir_all(folder.join("made")).unwrap();
    for lock in [
        "caribou-index.lock",
        "index.lock",
        "refs/heads/caribou.lock",
    ] {
        write(pool.kept(0, "copies/0/code/.git").join(lock), "");
    }
    let second = "test -e cache && mkdir made && echo > made/b";
    let (code, shown, said) = pool.run_script(&folder, "made", second);
    assert_eq!(code, 0, "{shown}{said}");
    assert!(!folder.join("made/a").exists() && folder.join("made/b").exists());
    let edits = "cat part/file; echo changed > part/file";
    assert_eq!(pool.run_script(&folder, "part/file", edits).1, "new\n");
}

#[test]
fn an_idle_machine_starts_a_job_at_once() {
    let pool = Pool::coordinator(&[json!({})], 1);
    pool.worker(0);
    let folder = pool.project();
    pool.prints(&folder, "true", "");
    let begun = Instant::now();
    pool.prints(&folder, "true", "");
    assert!(begun.elapsed().as_secs() < 3, "{:?}", begun.elapsed());
}

#[test]
fn a_job_goes_to_the_least_busy_machine_with_room() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.restart_with(json!({"disk_reserve_mb": 1000}));
    (0..4).for_each(|worker| pool.pretend(worker, 10));
    pool.is_loaded(0, 90, 8000, 9000);
    pool.is_loaded(1, 20, 8000, 9000);
    pool.is_loaded(2, 0, 100, 9000);
    pool.is_loaded(3, 0, 8000, 900);
    let place = |cores: &str| {
        let args = ["--cores", cores, "--ram-mb", "500", "--", "true"];
        pool.placed(pool.submit(&args))
    };
    assert_eq!(place("3"), Some(1));
    assert_eq!(place("7"), Some(1));
    assert_eq!(place("1"), Some(0), "a full machine was chosen");
    let shown = pool.run(&["status"]).1;
    assert!(shown.contains("90% busy, 8000 MB of memory"), "{shown}");
}

#[test]
fn status_in_a_project_lists_its_own_jobs() {
    let pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 1);
    let folder = pool.project();
    let own = pool.submit_from("", &folder, &["--", "true"]);
    pool.finish(0, own, 0, 1000);
    for _ in 0..20 {
        pool.finish(0, pool.submit(&["--", "true"]), 0, 1000);
    }
    pool.submit(&["--", "true"]);
    let shown_in = |folder: &Path| result(pool.command(&["status"]).current_dir(folder)).1;
    let shown = shown_in(&folder.join("part"));
    assert!(shown.contains(&format!("job {own} ")) && shown.matches("\njob ").count() == 1);
    assert!(shown.contains("other projects: 1;"), "{shown}");
    assert_eq!(shown_in(&pool.dir).matches("\njob ").count(), 21);
}

#[test]
fn a_job_can_name_its_machine() {
    let pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 2);
    pool.pretend(1, 4);
    let name = pool.name(0);
    let args = |cores| ["submit", "--on", &name, "--cores", cores, "--", "true"];
    let submit = || pool.submit(&args("2")[1..]);
    let (first, second) = (submit(), submit());
    assert_eq!(pool.placed(first), Some(0));
    assert_eq!(pool.placed(second), None, "it went elsewhere");
    pool.wait_for(second, &format!("waiting for room on {name}"));
    assert!(!pool.run(&args("3")).0, "it would wait for ever");
    let smaller = json!({"cores": 1, "ram_mb": 8000, "local": 1});
    let join = json!({"joins": 1, "mode": "up", "capacity": smaller, "speed": 1});
    pool.tell("join", 0, join);
    pool.wait_for(second, &format!("too big for {name}"));
    assert!(!pool.run(&["submit", "--on", "nowhere", "--", "true"]).0);
    pool.cancel(first);
    assert!(pool.run(&["forget", &name]).0);
    pool.wait_for(
        second,
        &format!("waiting for {name}, which is not in the pool"),
    );
}

#[test]
fn a_drained_machine_ends_its_job_and_gets_no_other_until_it_is_told() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 4);
    let name = pool.name(0);
    let first = pool.submit(&["--", "true"]);
    assert_eq!(pool.placed(first), Some(0));
    let drain = |pool: &Pool| {
        let mut waits = pool.command(&["drain", &name]);
        let waits = waits.stderr(Stdio::null()).stdout(Stdio::null()).spawn();
        pool.wait("drain", |p| p.is(0, "draining"));
        waits.unwrap()
    };
    let mut waits = drain(&pool);
    let next = pool.submit(&["--", "true"]);
    let why = format!("waiting: {name} is drained");
    pool.wait_for(next, &why);

    pool.restart_with(json!({}));
    pool.beat(0, json!([[first, 0]]));
    pool.wait_for(next, &why);
    assert!(waits.try_wait().unwrap().is_none(), "a job is still there");
    pool.finish(0, first, 0, 1);
    assert_eq!(waits.wait().unwrap().code(), Some(0));

    let capacity = json!({"cores": 4, "ram_mb": 8000, "local": 4});
    let join = json!({"joins": 1, "mode": "up", "capacity": capacity, "speed": 1});
    pool.tell("join", 0, join);
    pool.wait_for(next, &why);
    assert!(pool.is(0, "drained"));
    assert!(pool.run(&["undrain", &name]).0);
    pool.wait("a job", |p| p.placed(next) == Some(0));

    let mut waits = drain(&pool);
    assert!(pool.run(&["undrain", &name]).0);
    assert_eq!(waits.wait().unwrap().code(), Some(125), "it has a job");
    assert!(!pool.run(&["drain", "nowhere"]).0);
}

#[test]
fn a_job_is_sent_what_it_reads_or_waits_for_a_machine_that_has_it() {
    let pool = Pool::start();
    let folder = pool.project();
    let far = pool.dir.join("far");
    std::fs::create_dir(&far).unwrap();
    std::os::unix::fs::symlink(&far, folder.join("made")).unwrap();
    write(folder.join("cache"), "sent\n");
    let script = "cat ../cache ../made/data";
    let args = [
        "--in", "../cache", "--in", "../made", "--", "sh", "-c", script,
    ];
    let job = pool.submit_from("", &folder.join("part"), &args);
    let waits = format!(
        "waiting for any machine that has {} (not empty), which",
        far.display()
    );
    pool.wait_for(job, &waits);
    write(far.join("data"), "there\n");
    pool.submit(&["--in", "/", "--", "true"]);
    pool.wait_for(job, "completed");
    assert_eq!(read(pool.output(job)), "sent\nthere\n");

    write(folder.join("cache"), &"large".repeat(1 << 20));
    for (path, why) in [
        ("nothing", "No such file"),
        ("../far", "its full path"),
        ("cache", "too much to send"),
    ] {
        let (code, _, said) = pool.run_in(&folder, &["--in", path, "--", "true"]);
        assert!(code == 125 && said.contains(why), "{said}");
    }
}

fn seat(pool: &Pool, idle: &str) {
    let since = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
    let text = format!("IdleHint={idle}\nIdleSinceHint={}\n", since.as_micros());
    write(pool.dir.join("seat.new"), &text);
    std::fs::rename(pool.dir.join("seat.new"), pool.dir.join("seat")).unwrap();
}

#[test]
fn a_machine_drops_its_jobs_when_its_owner_returns() {
    let pool = Pool::coordinator(&[json!({"yields_to_owner": true}), json!({})], 30);
    pool.fake("systemd-detect-virt", "echo none; exit 1");
    pool.fake("loginctl", "cat DIR/seat");
    seat(&pool, "yes");
    pool.worker(0);
    let job = pool.submit_script("trap '' TERM; test $CARIBOU_ATTEMPT != 0 || sleep 600");
    pool.wait_for_start();

    seat(&pool, "no");
    pool.wait("owner", |p| p.is(0, "ownerBusy"));
    assert_eq!(pool.units(), "", "reported before it stopped");
    pool.wait_for(job, "waiting");
    let joins = |p: &Pool| p.query::<i64>("SELECT joins FROM nodes");
    let before = joins(&pool);
    pool.signal_worker(0, "KILL");
    pool.wait("restart", |p| joins(p) > before);
    assert!(pool.is(0, "ownerBusy"), "a restart forgot the owner");

    pool.worker(1);
    let status = pool.wait_for(job, "completed");
    assert!(
        status.contains(&format!("{}: completed", pool.name(1))),
        "{status}"
    );
    let counted = "SELECT count(*) FROM attempts WHERE fault IS NOT NULL AND attempt = 0";
    let how: String = pool.query("SELECT how FROM attempts WHERE attempt = 0");
    assert_eq!(how, "its machine's owner came back or stopped it");
    assert_eq!(pool.query::<i64>(counted), 0);

    seat(&pool, "yes");
    let left = Instant::now();
    pool.wait("up", |p| p.is(0, "up"));
    assert!(left.elapsed().as_millis() > 1500, "it did not wait");
}

#[test]
fn windows_says_when_the_owner_of_a_machine_in_wsl_is_here() {
    let pool = Pool::coordinator(&[json!({"yields_to_owner": true})], 30);
    pool.fake("systemd-detect-virt", "echo wsl");
    pool.fake("powershell.exe", "cat DIR/idle");
    let idle = |ms: &str| {
        write(pool.dir.join("idle.new"), ms);
        std::fs::rename(pool.dir.join("idle.new"), pool.dir.join("idle")).unwrap();
    };
    idle("3600000\r\n");
    pool.worker(0);
    idle("0\r\n");
    pool.wait("owner", |p| p.is(0, "ownerBusy"));
    idle("3600000\r\n");
    pool.wait("up", |p| p.is(0, "up"));
}

#[test]
fn a_command_goes_where_it_should_finish_soonest() {
    let pool = Pool::coordinator(&[], 1);
    for (worker, speed) in [(0, 100), (1, 300), (2, 200)] {
        pool.pretend_as_fast(worker, 4, speed);
    }
    let run = |command: &str, on: Option<usize>, exit: u32, ms: u32| {
        let named = on.map(|worker| pool.name(worker));
        let on = named.iter().flat_map(|name| ["--on", name]);
        let job = pool.submit(&on.chain(["--", command]).collect::<Vec<_>>());
        let worker = pool.placed(job).unwrap();
        pool.finish(worker, job, exit, ms);
        worker
    };
    assert_eq!(run("build", None, 0, 9000), 1, "not the fastest machine");
    run("build", Some(2), 0, 4000);
    assert_eq!(run("build", None, 0, 4000), 2, "not by its past runs");
    assert_eq!(run("other", None, 1, 10), 1, "by another command's runs");
    run("other", Some(2), 0, 5000);
    let next = run("other", None, 0, 5000);
    assert_eq!(next, 2, "a quick failure looked like a quick machine");
}

#[test]
fn a_job_waits_for_a_faster_machine_until_it_is_late() {
    let mut pool = Pool::coordinator(&[], 60);
    pool.restart_with(json!({"keep_machine_clear_after_minutes": 60}));
    for (worker, ms) in [(0, 10_000), (1, 60_000)] {
        pool.pretend(worker, 1);
        let job = pool.submit(&["--on", &pool.name(worker), "--", "build"]);
        pool.finish(worker, job, 0, ms);
    }
    let first = pool.submit(&["--on", &pool.name(0), "--", "build"]);
    let build = pool.submit(&["--", "build"]);
    let behind = format!(
        "waiting for {}, which should finish it sooner",
        pool.name(0)
    );
    pool.wait_for(build, &behind);
    pool.wait("the free machine", |p| {
        p.beat(0, json!([[first, 0]]));
        p.beat(1, json!([[build, 0]]));
        p.placed(build) == Some(1)
    });
}

#[test]
fn a_repeated_command_books_what_it_used() {
    let pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 4);
    let booked = |args: &[&str], peak: i64, cpu: i64| {
        let job = pool.submit(args);
        let booked = pool.beat(0, json!([]))["jobs"][0]["booked"].clone();
        let report = json!({"type": "complete", "job": job, "attempt": 0, "exit": 0, "run_ms": 1000, "peak_mb": peak, "cpu_ms": cpu});
        pool.tell("ended", 0, report);
        (
            booked["cores"].as_u64().unwrap(),
            booked["ram_mb"].as_u64().unwrap(),
        )
    };
    let (a, small) = (["--", "a"], ["--ram-mb", "50", "--", "a"]);
    assert_eq!(booked(&a, 200, 2500), (1, 64), "the default");
    assert_eq!(booked(&a, 10, 100), (3, 260), "the peak and 30% more");
    assert_eq!(booked(&small, 10, 100), (3, 50), "what was asked");
    assert_eq!(booked(&["--", "b"], 10, 100), (1, 64), "another command");
    for _ in 0..4 {
        booked(&a, 10, 100);
    }
    assert_eq!(booked(&a, 10, 100), (1, 64), "old runs no longer count");
    let quick = pool.submit(&["--", "d"]);
    pool.beat(0, json!([]));
    let report = json!({"type": "complete", "job": quick, "attempt": 0, "exit": 0, "run_ms": 0, "peak_mb": 1, "cpu_ms": 0});
    pool.tell("ended", 0, report);
    assert_eq!(booked(&["--", "d"], 10, 100), (1, 64), "no time at all");
    booked(&["--", "c"], i64::MAX, i64::MAX);
    let most = booked(&["--", "c"], 10, 100);
    assert_eq!(most, (4, 8000), "a report that cannot be true");

    let larger = json!({"cores": 1, "ram_mb": 90000, "local": 1});
    let join = json!({"joins": 0, "mode": "up", "capacity": larger, "speed": 1});
    pool.tell("join", 1, join);
    pool.tell("news", 0, json!({"paths": {"/data": true}}));
    let reads = ["--in", "/data", "--", "a"];
    booked(&reads, 7000, 100);
    assert_eq!(
        booked(&reads, 10, 100),
        (1, 8000),
        "all that a machine with the data has"
    );
}

#[test]
fn what_a_command_used_outlasts_cancelled_and_crashed_runs() {
    let pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 1);
    let booked = |command: &str, exit: Option<i64>, peak: i64| {
        let job = pool.submit(&["--", command]);
        let booked = pool.beat(0, json!([]))["jobs"][0]["booked"]["ram_mb"].clone();
        let report = json!({"type": "complete", "job": job, "attempt": 0, "exit": exit, "run_ms": 1000, "peak_mb": peak, "cpu_ms": 100});
        pool.tell("ended", 0, report);
        booked.as_u64().unwrap()
    };
    booked("a", Some(0), 200);
    for _ in 0..5 {
        booked("a", Some(1), 10);
    }
    assert_eq!(booked("a", Some(0), 200), 260, "after runs that crashed");
    let other = pool.submit(&["--", "other"]);
    for _ in 0..5 {
        pool.cancel(pool.submit(&["--", "a"]));
    }
    let report = json!({"type": "complete", "job": other, "attempt": 0, "exit": 0, "run_ms": 1000});
    pool.tell("ended", 0, report);
    assert_eq!(
        booked("a", Some(0), 200),
        260,
        "after jobs cancelled before they ran"
    );
    booked("b", None, 500);
    for _ in 0..5 {
        booked("b", Some(1), 10);
    }
    assert_eq!(booked("b", Some(0), 10), 650, "after running out of memory");
    for _ in 0..5 {
        booked("b", Some(0), 10);
    }
    assert_eq!(
        booked("b", Some(0), 10),
        64,
        "enough runs have finished well since"
    );
}

#[test]
fn copies_of_a_command_that_still_wait_hide_nothing_about_it() {
    let pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 1);
    let first = pool.submit(&["--", "a"]);
    pool.beat(0, json!([]));
    let waiting = [(); 11].map(|()| pool.submit(&["--", "a"]));
    pool.wait_for(waiting[10], "waiting for a machine with room");
    let report = json!({"type": "complete", "job": first, "attempt": 0, "exit": 0, "run_ms": 1000, "peak_mb": 200, "cpu_ms": 100});
    pool.tell("ended", 0, report);
    let facts = pool.facts();
    let asks = facts["asks"].as_array().unwrap();
    assert!(asks.len() >= waiting.len() - 1);
    assert!(
        asks.iter().all(|a| a["runs"] == json!([[1, [1000]]])),
        "{facts}"
    );
    pool.submit(&["--", "a"]);
    let booked: i64 = pool.query(
        "SELECT json_extract(value, '$.demand.ram_mb') FROM state, json_each(state.json, '$.queue') ORDER BY key DESC",
    );
    assert_eq!(booked, 260);
}

#[test]
fn the_coordinator_comes_back_by_itself_and_its_jobs_run_on() {
    let mut pool = Pool::coordinator(&[json!({})], 5);
    pool.worker(0);
    let go = pool.dir.join("go");
    let script = format!("until test -e {}; do sleep 0.05; done", go.display());
    let job = pool.submit_script(&script);
    pool.wait_for_start();
    pool.use_systemd();
    let (done, said) = pool.run(&["coordinator"]);
    assert!(done && said.starts_with("already running"), "{said}");
    let at_boot = systemctl(&["is-enabled", &pool.service()]);
    assert_eq!(at_boot.trim(), "enabled-runtime");
    let mut unread = pool.command(&["coordinator"]);
    let mut unread = unread.stdout(Stdio::piped()).spawn().unwrap();
    drop(unread.stdout.take());
    assert_eq!(unread.wait().unwrap().code(), Some(125), "it crashed");
    pool.systemd_restarts_it_after("KILL", 1);
    pool.systemd_restarts_it_after("STOP", 2);
    write(&go, "");
    pool.wait_for_first_try(job);
    systemctl(&["stop", &pool.service()]);
    pool.restart_coordinator();
    pool.wait("the port to be taken", |p| p.run(&["status"]).0);
    let (code, _, said) = result(&mut pool.command(&["coordinator"]));
    assert!(code == 125 && said.contains("not ready yet"), "{said}");
}

#[test]
fn a_broken_database_is_replaced_by_its_backup_or_an_empty_one() {
    let mut pool = Pool::start();
    let kept = pool.submit(&["--", "true"]);
    pool.wait_for(kept, "completed");
    let job = pool.submit(&["--", "sleep", "600"]);
    pool.wait_for_start();
    pool.use_systemd();
    let data = pool.dir.join("data");
    pool.wait("a backup", |_| {
        let saved = rusqlite::Connection::open(data.join("caribou-backup.db")).unwrap();
        saved.query_row("SELECT count(*) FROM jobs", [], |r| r.get(0)) == Ok(2)
    });
    write(data.join("caribou.db"), "not a database");
    let _ = std::fs::remove_file(data.join("caribou.db-wal"));
    pool.systemd_restarts_it_after("KILL", 1);
    assert!(pool.run(&["status"]).1.contains("the database broke"));
    pool.wait("worker", |p| p.is(0, "up"));
    pool.wait_for(kept, "completed");
    pool.wait_for(job, "lost with the database");
    let next = pool.submit(&["--", "true"]);
    assert!(next > job, "a number was given again");
    pool.wait_for(next, "completed");
    sleep(3000);
    assert_eq!(
        restarts(&pool.service()),
        "1",
        "a healthy coordinator was restarted"
    );

    systemctl(&["stop", &pool.service()]);
    pool.db().pragma_update(None, "user_version", 7).unwrap();
    let said = result(&mut pool.command(&["coordinator", "here"])).2;
    let advice =
        "caribou.db is from another version of caribou: install the newest, or move its folder";
    let advice = format!("{}/{advice}", data.display());
    assert!(said.contains(&advice), "{said}");

    std::fs::remove_file(data.join("caribou.db")).unwrap();
    write(data.join("caribou-backup.db"), "not a database");
    pool.restart_with(json!({}));
    assert_eq!(pool.count("true"), 0);
}

#[test]
fn nothing_is_lost_while_the_coordinators_disk_is_nearly_full() {
    let mut pool = Pool::start();
    let folder = pool.project();
    let go = pool.dir.join("go").display().to_string();
    let script = |more: &str| {
        format!(
            "echo first; until test -e {go}-$CARIBOU_JOB; do sleep 0.05; done; {more}; echo last; echo result > made"
        )
    };
    let short = script("true");
    let args = ["--out", "made", "--", "sh", "-c", &short];
    let long = pool.submit_script(&script("printf %0400000d 0"));
    let jobs = [long, pool.submit_from("", &folder, &args)];
    let short = pool.submit_script(&short);
    for job in [short, long, jobs[1]] {
        pool.wait("first", |p| p.status(job).contains("tail: first"));
    }
    pool.restart_with(json!({"disk_reserve_mb": u32::MAX}));
    for job in jobs {
        write(format!("{go}-{job}"), "");
        sleep(3000);
        let shown = pool.status(job);
        assert!(shown.contains("placed on"), "{shown}");
    }
    write(format!("{go}-{short}"), "");
    pool.wait_for(short, "completed");
    assert_eq!(read(pool.output(short)), "first\nlast\n");
    let results = ["for-each-ref", "refs/results"];
    assert_eq!(
        git(&pool.dir.join("data/code.git"), &results),
        "",
        "sent to a full disk"
    );
    pool.restart_with(json!({"disk_reserve_mb": 0}));
    for job in jobs {
        let mut attach = pool.command(&["attach", &job.to_string()]);
        let (code, shown, said) = result(attach.current_dir(&folder));
        assert!(code == 0 && shown.contains("last\n"), "{said}");
        pool.wait_for_first_try(job);
    }
    assert_eq!(read(folder.join("made")), "result\n");
    assert_eq!(read(pool.output(long)).len(), 400_011);
}

#[test]
fn only_the_owners_devices_are_answered_through_tailscale() {
    let mut pool = Pool::coordinator(&[json!({})], 30);
    let probe = std::net::UdpSocket::bind("0.0.0.0:0").unwrap();
    probe.connect("192.0.2.1:9").unwrap();
    let address = probe.local_addr().unwrap().ip().to_string();
    let dir = pool.dir.clone();
    pool.fake(
        "tailscale",
        "[ $1 = status ] && exec cat DIR/self
        tr '\\0' ' ' < /proc/$PPID/cmdline | grep -q ' coordinator ' && exec cat DIR/caller
        cat DIR/coordinator",
    );
    let name = pool.name(0);
    let this = |address: &str, state: &str| {
        let own = json!({"DNSName": format!("{name}.example.ts.net."), "TailscaleIPs": [address], "UserID": 7});
        let this = json!({"BackendState": state, "Self": own});
        write(dir.join("self"), &this.to_string());
    };
    let device = |file: &str, name: &str, user: u32| {
        let name = format!("{name}.example.ts.net.");
        let node = json!({"Node": {"Name": name, "User": user}});
        write(dir.join("new"), &node.to_string());
        std::fs::rename(dir.join("new"), dir.join(file)).unwrap();
    };
    let caller = |name: &str, user: u32| device("caller", name, user);
    device("coordinator", "host", 7);
    this(&address, "Running");
    caller(&name, 7);
    pool.restart_with(json!({"listen": format!("{address}:{}", pool.port)}));
    assert_eq!(result(&mut pool.command(&["worker"])).0, 0);
    pool.wait("a worker with its name in Tailscale", |p| p.is(0, "up"));
    let folder = pool.project();
    pool.prints(&folder, "cat part/file", "new\n");

    caller(&name, 8);
    let (code, _, said) = pool.run_in(&folder, &["--", "true"]);
    assert!(
        code == 125 && said.contains("not one of the owner's"),
        "{said}"
    );
    caller("other", 7);
    assert!(pool.run(&["status"]).0);
    pool.wait("silence", |p| !p.is(0, "up"));

    std::fs::remove_file(dir.join("caller")).unwrap();
    let mut waiting = pool.command(&["run", "--", "true"]).spawn().unwrap();
    sleep(500);
    caller(&name, 7);
    assert!(waiting.wait().unwrap().success(), "silence was a refusal");

    let mut stranger = TcpStream::connect(format!("{address}:{}", pool.port)).unwrap();
    caller(&name, 8);
    let mut answer = String::new();
    stranger.read_to_string(&mut answer).unwrap();
    assert!(answer.contains("not one of the owner's"), "{answer}");
    caller(&name, 7);

    device("coordinator", "host", 8);
    let (code, _, said) = result(&mut pool.command(&["status"]));
    assert!(
        code == 125 && said.contains("not one of the owner's"),
        "{said}"
    );
    std::fs::remove_file(dir.join("coordinator")).unwrap();
    let mut waiting = pool.command(&["run", "--", "true"]).spawn().unwrap();
    sleep(500);
    device("coordinator", "host", 7);
    assert!(waiting.wait().unwrap().success(), "silence was a refusal");

    this(&address, "Stopped");
    let (code, _, said) = result(&mut pool.command(&["status"]));
    assert!(code == 125 && said.contains("not this machine's address in Tailscale"));

    this("100.64.0.1", "Running");
    pool.restart_coordinator();
    let ended = pool.coordinator.as_mut().unwrap().wait().unwrap();
    assert!(!ended.success(), "it listens to everyone");
}

#[test]
fn a_job_that_ended_as_the_owner_returned_is_not_run_again() {
    let pool = Pool::coordinator(&[json!({"yields_to_owner": true})], 30);
    let ended = "ls DIR/data/*/attempts/*.report > /dev/null 2>&1";
    let wait = format!("until test -e DIR/before || {ended}; do sleep 0.02; done; cat DIR/seat");
    pool.fake("systemd-detect-virt", "echo none; exit 1");
    pool.fake("loginctl", &wait);
    seat(&pool, "yes");
    write(pool.dir.join("before"), "");
    pool.worker(0);
    let job = pool.submit(&["--", "sleep", "1"]);
    pool.wait_for_start();
    std::fs::remove_file(pool.dir.join("before")).unwrap();
    seat(&pool, "no");
    pool.wait_for_first_try(job);
}

#[test]
fn a_project_larger_than_the_free_disk_is_refused() {
    let mut pool = Pool::coordinator(&[], 30);
    pool.fake("df", "echo Avail; echo 11");
    pool.restart_with(json!({"disk_reserve_mb": 10}));
    let folder = pool.project();
    let noise = "head -c 2000000 /dev/urandom > project/noise";
    let mut sh = Command::new("sh");
    result(sh.args(["-c", noise]).current_dir(&pool.dir));
    let mut submit = pool.command(&["submit", "--", "true"]);
    let (code, _, said) = result(submit.current_dir(&folder));
    assert!(
        code == 125 && said.contains("maximum allowed size"),
        "{said}"
    );
}

#[test]
fn output_that_cannot_be_written_is_sent_again() {
    let pool = Pool::start();
    let folder = pool.dir.join("data/job-output");
    let lock = |mode| std::fs::set_permissions(&folder, PermissionsExt::from_mode(mode)).unwrap();
    lock(0o500);
    let ran = pool.dir.join("ran");
    let job = pool.submit_script(&format!("echo here; echo > {}", ran.display()));
    pool.wait("start", |_| ran.exists());
    sleep(500);
    lock(0o700);
    pool.wait_for(job, "completed");
    assert_eq!(read(pool.output(job)), "here\n");
}

#[test]
fn a_data_folder_is_private_and_has_one_coordinator() {
    let pool = Pool::coordinator(&[], 30);
    let data = std::fs::metadata(pool.dir.join("data")).unwrap();
    assert_eq!(data.permissions().mode() & 0o777, 0o700);
    pool.set("listen", "127.0.0.1:0".into());
    let (code, _, said) = result(&mut pool.command(&["coordinator", "here"]));
    assert!(
        code == 125 && said.contains("another coordinator"),
        "{said}"
    );
}

#[test]
fn a_report_about_another_machines_job_is_ignored() {
    let pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 4);
    pool.pretend(1, 4);
    let job = pool.submit(&["--on", &pool.name(0), "--", "true"]);
    let tell = |what: &str, worker: usize| {
        let text = format!("from {worker}");
        let message =
            json!({"type": "complete", "job": job, "attempt": 0, "exit": 0, "at": 0, "text": text});
        pool.tell(what, worker, message);
        pool.status(job)
    };
    assert!(!tell("output", 1).contains("from 1"));
    assert!(tell("ended", 1).contains("placed on"));
    assert!(tell("output", 0).contains("from 0"));
    assert!(tell("ended", 0).contains("completed"));
}

#[test]
fn a_clock_behind_the_saved_state_stops_the_coordinator() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 1);
    pool.kill_coordinator();
    let ahead = "UPDATE state SET json = json_set(json, '$.clock', json ->> '$.clock' + 3600000)";
    assert_eq!(pool.db().execute(ahead, []), Ok(1));
    let (code, _, said) = result(&mut pool.command(&["coordinator", "here"]));
    assert!(code == 125 && said.contains("Fix the clock"), "{said}");
}

#[test]
fn a_new_database_does_not_reuse_job_numbers() {
    let mut pool = Pool::coordinator(&[], 1);
    let old = pool.submit(&["--", "true"]);
    pool.kill_coordinator();
    for file in ["caribou.db", "caribou.db-wal", "caribou.db-shm"] {
        let _ = std::fs::remove_file(pool.dir.join("data").join(file));
    }
    pool.restart_coordinator();
    let new = pool.submit(&["--", "true"]);
    assert!(new > old, "{new} after {old}");
}

#[test]
fn a_coordinator_that_was_away_uses_a_machine_only_after_hearing_it() {
    let mut pool = Pool::coordinator(&[json!({})], 5);
    pool.worker(0);
    pool.pretend(1, 64);
    let begun = Instant::now();
    pool.restart_with(json!({}));
    let job = pool.submit(&["--", "sleep", "9"]);
    pool.wait("a machine", |p| p.placed(job).is_some());
    assert_eq!(pool.placed(job), Some(0));
    assert!(begun.elapsed().as_secs() < 4, "it waited for a heartbeat");
    assert!(pool.is(1, "suspect"));
}

#[test]
fn a_silent_machine_loses_its_job_sooner_if_the_job_is_young() {
    let pool = Pool::coordinator(&[], 60);
    pool.pretend(0, 4);
    let job = pool.submit(&["--", "true"]);
    assert_eq!(pool.placed(job), Some(0));
    let forget = || pool.run(&["forget", &pool.name(0)]).0;
    assert!(!forget(), "it has a job");
    let lease = || pool.beat(0, json!([[job, 0]]))["jobs"][0]["lease"].as_u64();
    assert_eq!(lease(), Some(120_000));
    sleep(3000);
    let shown = pool.status(job);
    assert!(
        shown.contains(" for 0h ") && !shown.contains(" 0h 0m"),
        "{shown}"
    );
    let (heard, last) = (Instant::now(), lease().unwrap());
    assert!((180_000..600_000).contains(&last), "{last}");
    pool.wait_for(job, "waiting");
    let silent = heard.elapsed().as_millis() as u64 * 60;
    assert!(silent >= last + 120_000, "{silent} {last}");
    assert!(pool.is(0, "suspect"));
    assert!(forget());
    assert!(!forget(), "it is gone");
    assert_eq!(pool.beat(0, json!([])), Value::Null);
}

#[test]
fn whatever_comes_after_the_lease_the_machine_was_lost() {
    let capacity = json!({"cores": 4, "ram_mb": 8000, "local": 4});
    let late = [
        (
            "ended",
            json!({"type": "complete", "attempt": 0, "exit": 0}),
        ),
        (
            "ended",
            json!({"type": "fail", "attempt": 0, "why": "killed", "lost": false}),
        ),
        (
            "join",
            json!({"joins": 1, "mode": "ownerBusy", "capacity": capacity, "speed": 1}),
        ),
        ("cancel", json!({})),
    ];
    let send = |(what, mut message): (&str, Value)| {
        let pool = Pool::coordinator(&[], 60);
        pool.pretend(0, 4);
        let job = pool.submit(&["--", "true"]);
        assert_eq!(pool.placed(job), Some(0));
        message["job"] = job.into();
        let ends = "SELECT json ->> '$.alloc[0].parts[0].deadline' FROM state";
        let now = || SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
        let holds = |ends: i64| now().as_millis() as i64 * 60 <= ends;
        while pool.query::<Option<i64>>(ends).is_some_and(holds) {
            sleep(1);
        }
        let said = pool.tell(what, 0, message.clone());
        assert_eq!(said["error"], Value::Null, "{said}");
        let how: String = pool.query("SELECT how || ', ' || ifnull(fault, '') FROM attempts");
        assert_eq!(how, "its machine was lost, lost", "{what} {message}");
    };
    std::thread::scope(|s| {
        late.map(|one| s.spawn(|| send(one)))
            .map(|sent| sent.join().unwrap())
    });
}

#[test]
fn the_kernel_is_told_who_sent_a_job_and_whether_it_is_overdue() {
    let pool = Pool::coordinator(&[], 60);
    pool.pretend(0, 1);
    let submit = |thread: &str| pool.submit_from(thread, &pool.dir, &["--", "true"]);
    let running = submit("a");
    let old = submit("b");
    sleep(3000);
    pool.beat(0, json!([[running, 0]]));
    let new = submit("a");
    pool.cancel(running);
    let facts = pool.facts();
    let [b, a] = facts["asks"].as_array().unwrap().as_slice() else {
        panic!("{facts}")
    };
    assert!(b["job"] == old && a["job"] == new && b["who"] != a["who"]);
    let number = |of: &Value, what: &str| of[what].as_u64().unwrap();
    let overdue =
        |ask| number(ask, "submitted") + number(&facts, "patience") <= number(&facts, "now");
    assert!(
        facts["patience"] == 120_000 && overdue(b) && !overdue(a),
        "{facts}"
    );
}

#[test]
fn a_job_that_failed_on_one_machine_goes_to_another() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.restart_with(json!({"first_retry_after_seconds": 0}));
    pool.pretend(0, 4);
    pool.pretend(1, 4);
    pool.is_loaded(1, 90, 8000, 90000);
    let jobs = [(); 3].map(|()| pool.submit(&["--", "true"]));
    for job in jobs {
        assert_eq!(pool.placed(job), Some(0));
    }
    for job in jobs {
        let why = "could not start";
        let failed = json!({"type": "fail", "job": job, "attempt": 0, "why": why, "lost": false});
        pool.tell("ended", 0, failed);
        assert_eq!(pool.placed(job), Some(1));
    }
    assert!(pool.run(&["status"]).1.contains("avoided"));
    assert_eq!(pool.placed(pool.submit(&["--", "true"])), Some(1));
}

#[test]
fn code_that_went_wrong_on_one_machine_is_tried_on_another() {
    let pool = Pool::coordinator(&[], 1);
    pool.pretend(0, 4);
    pool.pretend(1, 4);
    pool.is_loaded(1, 90, 8000, 90000);
    let requests = std::cell::Cell::new(0);
    let run_part = |tree: &str, exit: u32, part: Option<u32>| {
        requests.set(requests.get() + 1);
        let source =
            json!({"tree": tree, "commit": "", "top": "", "folder": "", "out": [], "resume": []});
        let submit = json!({"do": "submit", "command": ["test"], "submitter": "a", "project": "p",
            "request": requests.get().to_string(), "part": part, "needs": {}, "source": source});
        let job = pool.send(&submit)["job"].as_i64().unwrap();
        assert_eq!(pool.send(&submit)["job"], job, "sent twice, run twice");
        let worker = pool.placed(job).unwrap();
        let report = json!({"type": "complete", "job": job, "attempt": 0, "exit": exit});
        pool.tell("ended", worker, report);
        worker
    };
    let run = |tree: &str, exit: u32| run_part(tree, exit, None);
    assert_eq!(run_part("parts", 1, Some(1)), 0);
    let next = run_part("parts", 0, Some(2));
    assert_eq!(next, 0, "one part's error was held against the machine");
    for exit in [0, 1, 1, 1] {
        assert_eq!(run("flaky", exit), 0);
    }
    for tree in ["a", "b", "c"] {
        assert_eq!(run(tree, 1), 0);
        assert!(!pool.run(&["status"]).1.contains("avoided"));
        assert_eq!(run(tree, 0), 1, "it went back to where it failed");
    }
    assert!(pool.run(&["status"]).1.contains("avoided"));
    assert_eq!(run("d", 0), 1, "a machine that breaks commands was used");
}

#[test]
fn many_jobs_that_leave_something_behind_can_end_together() {
    let pool = Pool::with(json!({"cores": 16, "ram_mb": 8000}));
    let go = pool.dir.join("go");
    let script = format!(
        "(trap '' TERM; exec sleep 600) & until test -e {}; do sleep 0.05; done",
        go.display()
    );
    let jobs = [(); 14].map(|()| pool.submit_script(&script));
    pool.wait("start", |p| {
        p.units().matches("running").count() == jobs.len()
    });
    sleep(500);
    write(&go, "");
    for job in jobs {
        pool.wait_for_first_try(job);
    }
}

#[test]
fn an_unwell_machine_is_blamed_for_an_error() {
    let pool = Pool::coordinator(&[json!({"vram_mb": 100})], 30);
    pool.fake("nvidia-smi", "exit 9");
    pool.worker(0);
    let ended = |vram: &str| {
        let job = pool.submit(&["--vram-mb", vram, "--", "false"]);
        pool.wait("an end", |p| p.status(job).contains("attempt 0 on "));
        pool.status(job)
    };
    assert!(ended("0").contains(": failed after "));
    let shown = ended("10");
    assert!(shown.contains(": its machine's GPU does not answer"));
    pool.stop_worker(0);
    pool.set("disk_reserve_mb", u32::MAX.into());
    pool.worker(0);
    assert!(ended("0").contains("disk is nearly full"));
}

#[test]
fn a_job_lost_with_its_machine_too_often_is_given_up() {
    let mut pool = Pool::coordinator(&[], 1);
    pool.restart_with(json!({"first_retry_after_seconds": 0, "give_up_after_lost_machines": 2}));
    pool.pretend(0, 4);
    let job = pool.submit(&["--", "true"]);
    for (joins, mode, expected) in [
        (1, "ownerBusy", "waiting"),
        (2, "up", "placed on"),
        (3, "ownerBusy", "waiting"),
        (4, "up", "placed on"),
        (5, "up", "placed on"),
        (6, "up", "gave up"),
    ] {
        let capacity = json!({"cores": 4, "ram_mb": 8000, "local": 4});
        let join = json!({"joins": joins, "mode": mode, "capacity": capacity, "speed": 1});
        pool.tell("join", 0, join);
        let shown = pool.status(job);
        assert!(shown.contains(expected), "{joins} {mode}: {shown}");
    }
}

const BAD_KERNEL: &str = r#"while read -r line; do
    if [ -e DIR/hang ]; then rm DIR/hang; exec sleep 600; fi
    case "$line" in *'"type":"fill"'*)
        if [ -e DIR/refuse ]; then echo '{"error":"broken on purpose"}'; continue; fi;;
    esac
    printf '%s\n' "$line" | KERNEL
done"#;

#[test]
fn a_kernel_that_hangs_or_refuses_does_not_stop_running_jobs() {
    let mut pool = Pool::coordinator(&[], 1);
    let kernel = pool.fake("bad-kernel", &BAD_KERNEL.replace("KERNEL", KERNEL));
    pool.restart_with(json!({"kernel": kernel}));
    pool.pretend(0, 4);
    let running = pool.submit(&["--", "true"]);
    assert_eq!(pool.placed(running), Some(0));
    let refuse = pool.dir.join("refuse");
    write(&refuse, "");
    let beat = || pool.beat(0, json!([[running, 0]]));
    assert_eq!(beat()["jobs"][0]["job"], running);
    let waiting = pool.submit(&["--", "true"]);
    let shown = pool.status(waiting);
    assert!(
        shown.contains("waiting: jobs cannot be placed: broken on purpose"),
        "{shown}"
    );
    std::fs::remove_file(refuse).unwrap();
    write(pool.dir.join("hang"), "");
    beat();
    let shown = pool.wait_for(waiting, "placed on");
    assert_eq!(beat()["jobs"].as_array().unwrap().len(), 2);
    assert!(!shown.contains("cannot be placed"), "{shown}");
}

struct Script {
    pool: Pool,
    listener: TcpListener,
    mark: PathBuf,
    jobs: RefCell<Value>,
}

const LEASE: Duration = Duration::from_millis(2500);

impl Script {
    fn start() -> Script {
        let mut pool = Pool::coordinator(&[json!({})], 1);
        pool.kill_coordinator();
        let address = format!("127.0.0.1:{}", pool.port);
        let mut tries = (0..500).map(|_| TcpListener::bind(&address).inspect_err(|_| sleep(20)));
        let listener = tries.find_map(Result::ok).unwrap();
        let mut worker = pool.command(&["worker", &pool.name(0)]);
        let mut starting = worker.stdout(Stdio::null()).spawn().unwrap();
        let mark = pool.dir.join("ran");
        let script = Script {
            pool,
            listener,
            mark,
            jobs: json!({"jobs": []}).into(),
        };
        let config = json!({"workerLease": LEASE.as_millis() as u64, "coordinatorLease": 1000000,
            "stopTime": 1000, "hangLimit": 50000, "heartbeat": 300});
        script.answer("join", |_| json!({"config": config}));
        assert!(starting.wait().unwrap().success());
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
            assert!(begun.elapsed().as_secs() < 10, "nothing asked");
            sleep(5);
        }
    }
    fn answer(&self, kind: &str, reply: impl Fn(&Value) -> Value) -> Value {
        for _ in 0..200 {
            let (mut stream, request) = self.next_request();
            let answer = match request["do"].as_str().unwrap() {
                asked if asked == kind => reply(&request),
                "news" => continue,
                "renew" => self.jobs.borrow().clone(),
                _ => json!({"later": false}),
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
    fn give(&self, scripts: &[&str]) -> Value {
        let job = |(number, script): (usize, &&str)| {
            let script = format!("echo $CARIBOU_ATTEMPT >> {}; {script}", self.mark.display());
            json!({"job": number + 1, "attempt": 0, "command": ["sh", "-c", script], "project": "p",
                "source": null, "booked": {"cores": 1, "ram_mb": 64}, "lease": LEASE.as_millis() as u64})
        };
        let jobs: Vec<Value> = scripts.iter().enumerate().map(job).collect();
        let jobs = json!({"jobs": jobs});
        self.jobs.replace(jobs.clone());
        let first = self.answer("renew", |_| jobs.clone());
        assert!(first["load"]["ram_for_jobs_mb"].is_u64(), "{first}");
        let second = self.answer("renew", |_| {
            sleep(300);
            assert!(!self.running(), "started before it was listed");
            jobs.clone()
        });
        let running = second["running"].as_array().unwrap();
        assert!(running.len() == scripts.len() && running.contains(&json!([1, 0])));
        self.pool
            .wait("start", |_| lines(&self.mark) == scripts.len());
        jobs
    }
    fn running(&self) -> bool {
        self.pool.units().contains(".scope")
    }
}

#[test]
fn output_of_many_jobs_does_not_hold_up_a_heartbeat() {
    let script = Script::start();
    let jobs = script.give(&["while echo said; do sleep 0.01; done"; 8]);
    script.answer("renew", |_| jobs.clone());
    let mut pieces = 0;
    loop {
        let (mut stream, request) = script.next_request();
        match request["do"].as_str().unwrap() {
            "renew" if pieces > 0 => break,
            "renew" => {
                stream.write_all(format!("{jobs}\n").as_bytes()).unwrap();
                continue;
            }
            "output" => pieces += 1,
            _ => continue,
        }
        sleep(200);
        stream.write_all(b"{\"later\": false}\n").unwrap();
    }
    assert!(pieces < 6, "{pieces} pieces came first");
}

#[test]
fn a_job_starts_while_a_large_output_is_still_being_sent() {
    let script = Script::start();
    let mut jobs = script.give(&["head -c 1000000 /dev/zero | tr '\\0' a"]);
    script.answer("output", |_| {
        script.pool.wait("ended", |_| !script.running());
        json!({"later": false})
    });
    let mut second = jobs["jobs"][0].clone();
    second["job"] = json!(2);
    let touch = format!("echo >> {}; sleep 600", script.mark.display());
    second["command"] = json!(["sh", "-c", touch]);
    jobs["jobs"].as_array_mut().unwrap().push(second);
    script.jobs.replace(jobs);
    loop {
        let (mut stream, request) = script.next_request();
        let answer = match request["do"].as_str().unwrap() {
            "ended" => break,
            "output" => {
                sleep(400);
                json!({"later": false})
            }
            "renew" => script.jobs.borrow().clone(),
            _ => continue,
        };
        writeln!(stream, "{answer}").unwrap();
    }
    assert_eq!(lines(&script.mark), 2, "the output went first");
}

#[test]
fn what_finished_is_reported_even_if_its_worker_is_gone() {
    for stopped in [true, false] {
        let script = Script::start();
        script.give(&["echo said; exit 3"]);
        script.answer("ended", |_| {
            if stopped {
                systemctl(&["stop", "--no-block", &script.pool.worker_unit(0)]);
            } else {
                script.pool.signal_worker(0, "KILL");
            }
            Value::Null
        });
        let output = script.answer("output", |_| {
            let ready = |p: &Pool| systemctl(&["is-active", &p.worker_unit(0)]).trim() == "active";
            script.pool.wait("ready", |p| stopped || ready(p));
            json!({"later": true})
        });
        let report = script.answer("ended", |_| json!({}));
        assert!(output["text"] == "said\n" && report["exit"] == 3);
        script.answer("join", |_| Value::Null);
    }
}

#[test]
fn a_stopped_worker_with_a_report_left_takes_nothing_back() {
    let script = Script::start();
    script.give(&["echo said"]);
    let unit = script.pool.worker_unit(0);
    script.answer("output", |_| {
        systemctl(&["stop", "--no-block", &unit]);
        Value::Null
    });
    script.answer("output", |_| Value::Null);
    script.pool.wait("stopped", |_| {
        let asked = script.listener.accept();
        assert!(asked.is_err(), "it joined");
        systemctl(&["is-active", &unit]).trim() == "inactive"
    });
}

#[test]
fn a_report_that_is_always_refused_keeps_no_machine_away() {
    let script = Script::start();
    script.give(&["echo said"]);
    script.answer("output", |_| {
        script.pool.signal_worker(0, "KILL");
        Value::Null
    });
    let joins = (0..20).any(|_| {
        let (mut stream, request) = script.next_request();
        let _ = writeln!(stream, "{}", json!({"error": "broken on purpose"}));
        request["do"] == "join"
    });
    assert!(joins);
}

#[test]
fn a_worker_times_its_lease_from_when_it_asked() {
    let script = Script::start();
    let mut jobs = script.give(&["sleep 600", "sleep 601"]);
    jobs["jobs"][1]["lease"] = json!(600_000);
    let asked = std::cell::Cell::new(Instant::now());
    script.answer("renew", |_| {
        asked.set(Instant::now());
        sleep(1500);
        jobs.clone()
    });
    let Script { pool, listener, .. } = script;
    drop(listener);
    pool.wait("stop", |p| p.units().lines().count() == 1);
    let took = asked.get().elapsed();
    let allowed = LEASE - Duration::from_millis(500)..LEASE + Duration::from_millis(900);
    assert!(allowed.contains(&took), "{took:?}");
}

#[test]
fn a_silent_coordinator_delays_a_stop_by_one_request_at_most() {
    let script = Script::start();
    let first = "case \"$*\" in *' stop '*) pkill -f DIR/ran; sleep 0.3; esac";
    let systemctl = format!("{first}; exec /usr/bin/systemctl \"$@\"");
    script.pool.fake("systemctl", &systemctl);
    let prints = "while :; do echo x; sleep 0.05; done";
    let jobs = script.give(&[prints, prints, "sleep 1"]);
    script.answer("renew", |_| jobs.clone());
    let silent = Instant::now();
    script.pool.wait("stop", |_| !script.running());
    assert!(silent.elapsed().as_secs() < 7, "{:?}", silent.elapsed());
    for _ in 0..3 {
        let report = script.answer("ended", |_| json!({}));
        let ended = report["job"] == 3;
        assert_eq!(report["type"] == "complete", ended, "{report}");
        assert_eq!(report["lost"] == true, !ended, "{report}");
    }
}

#[test]
fn a_worker_never_repeats_an_attempt_and_reports_until_it_is_heard() {
    let script = Script::start();
    let job = script.give(&["true"]);
    let unheard = script.answer("ended", |_| Value::Null);
    let first = script.answer("ended", |_| json!({}));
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
    let jobs = script.give(&["true", "sleep 600"]);
    for _ in 0..3 {
        let report = script.answer("ended", |_| json!({"error": "broken on purpose"}));
        assert_eq!(report["job"], 1);
        let beat = script.answer("renew", |_| jobs.clone());
        assert_eq!(beat["running"], json!([[2, 0], [1, 0]]), "its lease ends");
    }
    assert!(script.running());
}
