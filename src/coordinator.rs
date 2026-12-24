use crate::access::Access;
use crate::code;
use crate::service::{self, still_alive, tell_systemd};
use crate::wire::{self, DAY_MS, Fatal, Res, Settings};
use rusqlite::{Connection, ErrorCode, OptionalExtension, params};
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::net::{TcpListener, TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::time::{Duration, Instant};

const SCHEMA: &str = "
  CREATE TABLE IF NOT EXISTS state (one INTEGER PRIMARY KEY CHECK (one = 1), json TEXT NOT NULL,
    last_event INTEGER NOT NULL);
  CREATE TABLE IF NOT EXISTS events (id INTEGER PRIMARY KEY, now INTEGER NOT NULL, event TEXT NOT NULL);
  CREATE TABLE IF NOT EXISTS nodes (id INTEGER PRIMARY KEY, name TEXT UNIQUE NOT NULL,
    joins INTEGER NOT NULL DEFAULT 0);
  CREATE TABLE IF NOT EXISTS jobs (id INTEGER PRIMARY KEY, request TEXT UNIQUE NOT NULL,
    submitter TEXT NOT NULL, project TEXT NOT NULL, command TEXT NOT NULL, source TEXT, tree TEXT,
    submitted INTEGER NOT NULL, placed INTEGER, fails INTEGER NOT NULL DEFAULT 0, outcome TEXT, closed INTEGER,
    machine TEXT, result TEXT, delivered INTEGER NOT NULL DEFAULT 0);
  CREATE TABLE IF NOT EXISTS attempts (job INTEGER NOT NULL, attempt INTEGER NOT NULL,
    machine TEXT NOT NULL, ended INTEGER NOT NULL, how TEXT NOT NULL,
    fault TEXT, exit INTEGER, run_ms INTEGER,
    cpu_ms INTEGER, peak_mb INTEGER, busy_percent INTEGER, PRIMARY KEY (job, attempt)) WITHOUT ROWID;
  CREATE INDEX IF NOT EXISTS attempts_there ON attempts (machine, ended);
  CREATE INDEX IF NOT EXISTS attempts_how ON attempts (machine, how, ended);
  CREATE INDEX IF NOT EXISTS jobs_open ON jobs (id) WHERE closed IS NULL;
  CREATE INDEX IF NOT EXISTS jobs_owed ON jobs (result) WHERE result IS NOT NULL AND delivered = 0;
  CREATE INDEX IF NOT EXISTS jobs_closed ON jobs (closed);
  CREATE INDEX IF NOT EXISTS jobs_alike ON jobs (project, command);
  CREATE INDEX IF NOT EXISTS jobs_same ON jobs (tree, command) WHERE tree IS NOT NULL;
  CREATE INDEX IF NOT EXISTS jobs_turns ON jobs (submitter, closed);";

/// Two of these fit in the time a worker waits for an answer.
const KERNEL_TIMEOUT: Duration = Duration::from_secs(2);
const BROKEN: &str = "broken-database-";
const TAIL_BYTES: u64 = 2000;
const NEWS_BYTES: u64 = 128 * 1024;

struct Kernel {
    path: PathBuf,
    process: Option<(Child, Sender<String>, Receiver<String>)>,
}

/// Passes lines to the kernel and back, so that a kernel that hangs only holds up this thread.
fn talk(
    mut input: ChildStdin,
    output: ChildStdout,
    lines: Receiver<String>,
    replies: Sender<String>,
) {
    let mut output = BufReader::new(output);
    for line in lines {
        let mut reply = String::new();
        let talked = input
            .write_all(line.as_bytes())
            .and_then(|()| output.read_line(&mut reply));
        if talked.is_err() || replies.send(reply).is_err() {
            return;
        }
    }
}

impl Kernel {
    fn ask(&mut self, request: &Value) -> Res<Value> {
        let line = format!("{request}\n");
        let reply = self.exchange(&line).or_else(|_| {
            self.stop();
            self.exchange(&line).inspect_err(|_| self.stop())
        })?;
        match reply["error"].as_str() {
            Some(e) => Err(format!("kernel: {e}").into()),
            None => Ok(reply),
        }
    }
    fn exchange(&mut self, line: &str) -> Res<Value> {
        if self.process.is_none() {
            let mut child = Command::new(&self.path)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .map_err(|e| format!("{}: {e}", self.path.display()))?;
            let input = child.stdin.take().ok_or("kernel stdin")?;
            let output = child.stdout.take().ok_or("kernel stdout")?;
            let ((lines, to_send), (to_reply, replies)) = (mpsc::channel(), mpsc::channel());
            std::thread::spawn(move || talk(input, output, to_send, to_reply));
            self.process = Some((child, lines, replies));
        }
        let (_, lines, replies) = self.process.as_ref().ok_or("kernel")?;
        lines.send(line.into())?;
        let reply = replies
            .recv_timeout(KERNEL_TIMEOUT)
            .map_err(|_| "the kernel did not answer")?;
        Ok(serde_json::from_str(&reply)?)
    }
    fn stop(&mut self) {
        if let Some((mut child, ..)) = self.process.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

struct NewJob<'a> {
    id: i64,
    request: &'a str,
    submitter: &'a str,
    project: &'a str,
    command: &'a Value,
    source: &'a Value,
    machine: Option<&'a str>,
}

/// A request for news that waits for its answer.
struct Held {
    request: Value,
    reply: Sender<Value>,
    since: Instant,
}

struct Coordinator {
    db: Connection,
    data: PathBuf,
    /// The disk is nearly full, so the space left is kept for the database.
    full: Arc<AtomicBool>,
    output: PathBuf,
    store: PathBuf,
    kernel: Kernel,
    settings: Settings,
    config: Value,
    state: Value,
    scale: u64,
    started: Instant,
    heard: HashMap<i64, Instant>,
    loads: HashMap<i64, Value>,
    /// What the kernel last said about filling: `promise`, `tooBig`, `waits`, `pausing` and `resting`.
    told: Value,
    /// Why jobs cannot be placed right now, or empty.
    trouble: String,
}

/// What the kernel needs to know about an open job but does not keep.
struct Open {
    machine: Option<String>,
    submitted: i64,
    placed: i64,
    /// The same number for every open job of one submitter, whose last job closed at `since`.
    who: usize,
    since: i64,
}

fn items(v: &Value) -> impl Iterator<Item = &Value> {
    v.as_array().into_iter().flatten()
}

fn same(a: &Value, b: &Value) -> bool {
    ["nodes", "queue", "alloc", "next"]
        .iter()
        .all(|k| a[k] == b[k])
}

/// A number that changes with the schema, so that a database from another version is noticed.
fn schema_number() -> i32 {
    let mix = |sum: i32, byte| sum.wrapping_mul(31).wrapping_add(i32::from(byte));
    SCHEMA.bytes().fold(1, mix)
}

fn use_database(path: &Path) -> Res<Connection> {
    let db = Connection::open(path)?;
    let made_by: i32 = db.query_row("PRAGMA user_version", [], |r| r.get(0))?;
    let tables: i64 = db.query_row("SELECT count(*) FROM sqlite_schema", [], |r| r.get(0))?;
    if tables > 0 && made_by != schema_number() {
        let path = path.display();
        return Err(format!("{path} is from another version of pool: move it away").into());
    }
    db.pragma_update(None, "user_version", schema_number())?;
    db.pragma_update(None, "journal_mode", "WAL")?;
    db.pragma_update(None, "synchronous", "FULL")?;
    db.execute_batch(SCHEMA)?;
    let found: String = db.query_row("PRAGMA quick_check(1)", [], |r| r.get(0))?;
    if found != "ok" {
        let code = rusqlite::ffi::Error::new(rusqlite::ffi::SQLITE_CORRUPT);
        return Err(rusqlite::Error::SqliteFailure(code, Some(found)).into());
    }
    Ok(db)
}

/// Sets a broken database aside and starts an empty one, which is safe: every worker has to join
/// again, and joining stops its jobs.
fn open_database(data: &Path) -> Res<Connection> {
    let path = data.join("pool.db");
    use_database(&path).or_else(|e| {
        let broken = [ErrorCode::DatabaseCorrupt, ErrorCode::NotADatabase];
        let code = e.downcast_ref::<rusqlite::Error>();
        let code = code.and_then(rusqlite::Error::sqlite_error_code);
        if !code.is_some_and(|c| broken.contains(&c)) {
            return Err(e);
        }
        let aside = data.join(format!("{BROKEN}{}", wire::now_ms(1)));
        println!("the database is broken: {e}");
        std::fs::create_dir(&aside)?;
        for name in ["pool.db-wal", "pool.db-shm", "pool.db"] {
            let old = data.join(name);
            if old.exists() {
                std::fs::rename(old, aside.join(name))?;
            }
        }
        use_database(&path)
    })
}

impl Coordinator {
    fn open(settings: &Settings) -> Res<Coordinator> {
        let data = settings.path("data")?;
        std::fs::create_dir_all(&data)?;
        let db = open_database(&data)?;
        let saved: Option<String> = db
            .query_row("SELECT json FROM state", [], |r| r.get(0))
            .optional()?;
        let output = data.join("job-output");
        if saved.is_none() && output.exists() {
            let old = data.join(format!("job-output-until-{}", wire::now_ms(1)));
            std::fs::rename(&output, old)?;
        }
        std::fs::create_dir_all(&output)?;
        let store = data.join("code.git");
        code::open_store(&store)?;
        let state = saved.map_or(Ok(Value::Null), |s| serde_json::from_str(&s))?;
        let mut kernel = Kernel {
            path: settings.path("kernel")?,
            process: None,
        };
        let config = kernel.ask(&json!({"config": true}))?;
        let scale = settings.num("time_scale")?.max(1);
        let mut c = Coordinator {
            db,
            data,
            full: Arc::new(AtomicBool::new(false)),
            output,
            store,
            kernel,
            settings: settings.clone(),
            config,
            state,
            scale,
            started: Instant::now(),
            heard: HashMap::new(),
            loads: HashMap::new(),
            told: Value::Null,
            trouble: String::new(),
        };
        c.clock()?;
        c.look_at_disk()?;
        Ok(c)
    }

    fn clock(&self) -> Res<u64> {
        let now = wire::now_ms(self.scale);
        let saved = self.state["clock"].as_u64().unwrap_or(0);
        let allowed = self.settings.num("clock_error_seconds")? * 1000 * self.scale;
        if now + allowed < saved {
            return Err(Fatal(
                "the clock is behind the saved state, so leases would not expire. \
                              Fix the clock, then start again",
            )
            .into());
        }
        Ok(now)
    }

    fn event(&mut self, event: Value, new_job: Option<NewJob>) -> Res<bool> {
        let now = self.clock()?;
        let reply = self
            .kernel
            .ask(&json!({"now": now, "state": self.state, "event": event}))?;
        let next = reply["state"].clone();
        if !next.is_object() {
            return Err("kernel returned no state".into());
        }
        let changed = !same(&self.state, &next);
        if event["type"] == "fill" {
            self.told = reply.clone();
        }
        if event["type"] == "fill" && !changed {
            return Ok(false);
        }

        let tx = self.db.transaction()?;
        if let Some(job) = new_job {
            tx.execute(
                "INSERT INTO jobs (id, request, submitter, project, command, source, submitted, machine, tree)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9)",
                params![
                    job.id,
                    job.request,
                    job.submitter,
                    job.project,
                    job.command.to_string(),
                    Some(job.source).filter(|s| s.is_object()).map(Value::to_string),
                    now as i64,
                    job.machine,
                    job.source["tree"].as_str()
                ],
            )?;
        }
        tx.execute(
            "INSERT INTO events (now, event) VALUES (?1, ?2)",
            params![now as i64, event.to_string()],
        )?;
        tx.execute(
            "INSERT INTO state VALUES (1, ?1, ?2)
             ON CONFLICT (one) DO UPDATE SET json = excluded.json, last_event = excluded.last_event",
            params![next.to_string(), tx.last_insert_rowid()],
        )?;
        let lost = ("its machine was lost", Some("lost"));
        let (outcome, fault) = match event["type"].as_str() {
            Some("complete") if event["out_of_memory"] == true => ("out of memory", Some("job")),
            Some("complete") if event["exit"] == 0 => ("completed", Some("job")),
            Some("complete") => ("failed", Some("job")),
            Some("cancel") if event["gave_up"] == true => ("gave up", None),
            Some("cancel") => ("cancelled", None),
            Some("fail") if event["exit"].is_null() => {
                (event["why"].as_str().unwrap_or(lost.0), lost.1)
            }
            Some("fail") => (event["why"].as_str().unwrap_or("killed"), Some("unknown")),
            Some("join") if event["node"]["mode"] == "ownerBusy" => {
                ("its machine's owner came back", None)
            }
            _ => lost,
        };
        for id in items(&reply["closed"]) {
            tx.execute(
                "UPDATE jobs SET closed = ?2, outcome = ?3 WHERE id = ?1",
                params![id.as_i64(), now as i64, outcome],
            )?;
        }
        if changed && matches!(event["type"].as_str(), Some("complete" | "fail")) {
            tx.execute(
                "UPDATE jobs SET fails = fails + ?2, result = ?3 WHERE id = ?1",
                params![
                    event["job"].as_i64(),
                    i64::from(event["exit"].is_i64() && event["type"] == "fail"),
                    event["result"].as_str()
                ],
            )?;
        }
        let key = |alloc: &Value| {
            let spec = &alloc["spec"];
            (spec["id"].as_i64(), spec["attempts"].as_i64())
        };
        let still: HashSet<_> = items(&next["alloc"]).map(key).collect();
        let before: HashSet<_> = items(&self.state["alloc"]).map(key).collect();
        for (job, _) in still.difference(&before) {
            tx.execute(
                "UPDATE jobs SET placed = ?2 WHERE id = ?1",
                params![job, now as i64],
            )?;
        }
        for ended in items(&self.state["alloc"]).filter(|a| !still.contains(&key(a))) {
            let (job, attempt) = key(ended);
            let node = &ended["parts"][0]["node"];
            let named = event["job"] == ended["spec"]["id"] || event["node"]["id"] == *node;
            let (outcome, fault) = if named { (outcome, fault) } else { lost };
            let number = |name: &str| event[name].as_i64().filter(|_| named);
            tx.execute(
                "INSERT INTO attempts SELECT ?1, ?2, name, ?4, ?5, ?11, ?6, ?7, ?8, ?9, ?10
                 FROM nodes WHERE id = ?3",
                params![
                    job,
                    attempt,
                    node.as_i64(),
                    now as i64,
                    outcome,
                    number("exit"),
                    number("run_ms"),
                    number("cpu_ms"),
                    number("peak_mb"),
                    number("busy_percent"),
                    fault
                ],
            )?;
        }
        tx.commit()?;
        self.state = next;
        Ok(changed)
    }

    fn beat(&self) -> Res<Duration> {
        let beat = self.config["heartbeat"].as_u64().ok_or("kernel config")?;
        Ok(Duration::from_millis(beat / self.scale))
    }

    fn look_at_disk(&mut self) -> Res<()> {
        let measured = wire::disk_free_mb(&self.data).inspect_err(|e| {
            println!("disk not measured: {e}");
        });
        let free = measured.unwrap_or(u64::MAX);
        let full = free < self.settings.num("disk_reserve_mb")?;
        if full != self.full.swap(full, Ordering::Relaxed) {
            println!("{free} MB of disk is free");
        }
        Ok(())
    }

    /// What the owner should know, for `pool status`.
    fn notes(&self) -> Res<Vec<String>> {
        let mut notes = Vec::new();
        if !self.trouble.is_empty() {
            notes.push(format!("jobs cannot be placed: {}", self.trouble));
        }
        if self.full.load(Ordering::Relaxed) {
            let disk = "the coordinator's disk is nearly full, so code, output and results wait";
            notes.push(disk.into());
        }
        for entry in std::fs::read_dir(&self.data)? {
            let path = entry?.path();
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if name.starts_with(BROKEN) {
                notes.push(format!(
                    "the database broke and the pool started an empty one; delete {} to hide this",
                    path.display()
                ));
            }
        }
        Ok(notes)
    }

    fn tick(&mut self) -> Res<()> {
        self.look_at_disk()?;
        let limit = self.beat()? * self.settings.num("suspect_after_heartbeats")? as u32;
        for id in self.silent(limit) {
            self.event(json!({"type": "suspect", "node": id}), None)?;
        }
        self.settle()
    }

    fn place_jobs(&mut self) -> Res<()> {
        let limit = self.settings.num("give_up_after")? as i64;
        let most_lost = self.settings.num("give_up_after_lost")? as i64;
        let hopeless: Vec<i64> = self
            .db
            .prepare(
                "SELECT id FROM jobs WHERE closed IS NULL AND (fails >= ?1 OR ?2 <=
                   (SELECT count(*) FROM attempts WHERE job = id AND fault = 'lost'))",
            )?
            .query_map([limit, most_lost], |r| r.get(0))?
            .collect::<Result<_, _>>()?;
        for id in hopeless {
            self.event(json!({"type": "cancel", "job": id, "gave_up": true}), None)?;
        }
        let facts = self.facts()?;
        self.event(json!({"type": "fill", "facts": facts}), None)?;
        Ok(())
    }

    /// Everything the kernel needs to know to decide who goes next, and where.
    fn facts(&self) -> Res<Value> {
        let open = self.open_jobs()?;
        let ids: HashMap<String, i64> = self.names()?.into_iter().map(|(id, n)| (n, id)).collect();
        let patience = self.settings.num("hold_after_minutes")? * 60 * 1000;
        let cutoff = self.clock()?.saturating_sub(patience) as i64;
        let mut queue: Vec<i64> = items(&self.state["queue"])
            .filter_map(|job| job["id"].as_i64())
            .collect();
        queue.sort();
        let mut asks = Vec::new();
        for id in queue {
            let job = open
                .get(&id)
                .ok_or("a waiting job is not in the database")?;
            let failures = self.failures_of(id)?;
            let failed: Vec<i64> = failures
                .iter()
                .map(|(name, _)| ids.get(name).copied().unwrap_or(0))
                .collect();
            let erred = self.erred(id)?;
            let runs: Vec<Value> = self
                .runs_like(id)?
                .into_iter()
                .map(|(machine, times)| json!([ids.get(&machine), times]))
                .collect();
            asks.push(json!({"job": id, "who": job.who, "since": job.since,
                "overdue": job.submitted <= cutoff, "runs": runs,
                "failed": failed, "erred": erred, "lastFailed": failures.iter().map(|f| f.1).max().unwrap_or(0),
                "only": job.machine.as_ref().and_then(|name| ids.get(name))}));
        }
        let mut placed = Vec::new();
        let mut going = Vec::new();
        for alloc in items(&self.state["alloc"]) {
            let id = alloc["spec"]["id"].as_i64().unwrap_or(0);
            let job = open.get(&id).ok_or("a placed job is not in the database")?;
            let machine = self.name(&alloc["parts"][0]["node"])?;
            let runs = self.runs_like(id)?.remove(&machine).unwrap_or_default();
            placed.push(job.who);
            going.push(json!({"job": id, "placed": job.placed, "runs": runs}));
        }
        let least_disk = self.settings.num("disk_reserve_mb")?;
        let mut seen = Vec::new();
        for node in items(&self.state["nodes"]) {
            let Some(load) = node["id"].as_i64().and_then(|id| self.loads.get(&id)) else {
                continue;
            };
            let low = load["disk_free_mb"].as_u64() < Some(least_disk);
            let free: Vec<Value> = items(&self.config["kinds"])
                .zip(items(&node["cap"]))
                .map(|(kind, cap)| match kind.as_str() {
                    _ if low => 0.into(),
                    Some("ram_mb") => load["ram_free_mb"].clone(),
                    _ => cap.clone(),
                })
                .collect();
            seen.push(json!({"node": node["id"], "busy": load["busy_percent"], "free": free}));
        }
        Ok(
            json!({"asks": asks, "placed": placed, "seen": seen, "going": going,
            "step": self.settings.num("load_step_percent")?.max(1),
            "margin": self.settings.num("time_margin_percent")?,
            "now": self.clock()?, "pause": self.settings.num("retry_after_seconds")? * 1000,
            "trouble": self.machines_in_trouble()?, "tooMany": self.settings.num("give_up_after")?,
            "rest": self.settings.num("machine_rest_minutes")? * 60 * 1000}),
        )
    }

    /// Where and when a job's attempts failed or were lost.
    fn failures_of(&self, job: i64) -> Res<Vec<(String, i64)>> {
        let mut query = self.db.prepare(
            "SELECT machine, ended FROM attempts WHERE job = ?1 AND fault IN ('unknown', 'lost')",
        )?;
        let rows = query.query_map([job], |r| Ok((r.get(0)?, r.get(1)?)))?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    /// Machines where the same code and command exited with an error and never finished well.
    fn erred(&self, job: i64) -> Res<Vec<i64>> {
        let mut query = self.db.prepare(
            "SELECT nodes.id FROM jobs AS this JOIN jobs AS other
               ON other.tree = this.tree AND other.command = this.command AND other.project = this.project
             JOIN attempts ON job = other.id JOIN nodes ON name = attempts.machine
             WHERE this.id = ?1 GROUP BY nodes.id
             HAVING max(how = 'failed') AND NOT max(how = 'completed')",
        )?;
        let rows = query.query_map([job], |r| r.get(0))?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    /// For each machine, how many different jobs went wrong there since one last finished well. An
    /// error exit counts only if the same code and command finished well on another machine.
    fn machines_in_trouble(&self) -> Res<Vec<(i64, (i64, i64))>> {
        let mut query = self.db.prepare(
            "SELECT nodes.id, count(DISTINCT job), max(ended) FROM nodes JOIN attempts AS bad ON machine = name
             WHERE ended > (SELECT coalesce(max(ended), 0) FROM attempts
               WHERE machine = name AND how = 'completed')
             AND (fault = 'unknown' OR (how = 'failed' AND EXISTS (SELECT 1 FROM jobs AS this
               JOIN jobs AS other ON other.tree = this.tree AND other.command = this.command
                 AND other.project = this.project
               JOIN attempts AS good ON good.job = other.id
               WHERE this.id = bad.job AND good.how = 'completed')))
             GROUP BY nodes.id",
        )?;
        let rows = query.query_map([], |r| Ok((r.get(0)?, (r.get(1)?, r.get(2)?))))?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    fn silent(&self, limit: Duration) -> Vec<Value> {
        let up = items(&self.state["nodes"]).filter(|n| n["mode"] == "up");
        let last_heard = |id: &Value| {
            let heard = id.as_i64().and_then(|id| self.heard.get(&id));
            heard.unwrap_or(&self.started).elapsed()
        };
        up.map(|node| node["id"].clone())
            .filter(|id| last_heard(id) > limit)
            .collect()
    }

    fn open_jobs(&self) -> Res<HashMap<i64, Open>> {
        let mut query = self.db.prepare(
            "WITH mine AS (SELECT id, submitter, machine, submitted, placed FROM jobs WHERE closed IS NULL)
             SELECT id, machine, submitted, dense_rank() OVER (ORDER BY mine.submitter), coalesce(last, 0),
               coalesce(placed, 0)
             FROM mine LEFT JOIN (SELECT submitter, max(closed) AS last FROM jobs
               WHERE submitter IN (SELECT submitter FROM mine) GROUP BY submitter) AS theirs
             ON theirs.submitter = mine.submitter",
        )?;
        let rows = query.query_map([], |r| {
            let who: i64 = r.get(3)?;
            let job = Open {
                machine: r.get(1)?,
                submitted: r.get(2)?,
                who: who as usize,
                since: r.get(4)?,
                placed: r.get(5)?,
            };
            Ok((r.get(0)?, job))
        })?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    fn names(&self) -> Res<HashMap<i64, String>> {
        let mut query = self.db.prepare("SELECT id, name FROM nodes")?;
        let rows = query.query_map([], |r| Ok((r.get(0)?, r.get(1)?)))?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    /// How long the last completed runs of the same command in the same project took, sorted, for
    /// each machine where the command itself ended.
    fn runs_like(&self, job: i64) -> Res<HashMap<String, Vec<u64>>> {
        let most = self.settings.num("recent_runs")?;
        let mut query = self.db.prepare(
            "SELECT machine, how = 'completed', run_ms FROM (SELECT id FROM jobs WHERE (project, command) =
               (SELECT project, command FROM jobs WHERE id = ?1) ORDER BY id DESC LIMIT ?2)
             JOIN attempts ON job = id WHERE fault = 'job' ORDER BY job DESC",
        )?;
        let limit = most * 2 * items(&self.state["nodes"]).count() as u64;
        let mut runs: HashMap<String, Vec<u64>> = HashMap::new();
        let mut rows = query.query([job, limit as i64])?;
        while let Some(row) = rows.next()? {
            let times = runs.entry(row.get(0)?).or_default();
            let took: Option<i64> = row.get(2)?;
            if row.get(1)? && times.len() < most as usize {
                times.extend(took.map(|ms| ms as u64));
            }
        }
        runs.values_mut().for_each(|times| times.sort());
        Ok(runs)
    }

    /// What the last runs of a command used, with some spare memory, but never under the default.
    fn learned_needs(&self, project: &str, command: &Value) -> Res<Value> {
        let mut query = self.db.prepare(
            "SELECT max(peak_mb), max((cpu_ms + run_ms - 1) / max(run_ms, 1)) FROM
               (SELECT id FROM jobs WHERE project = ?1 AND command = ?2 ORDER BY id DESC LIMIT ?3)
             JOIN attempts ON job = id",
        )?;
        let recent = self.settings.num("recent_runs")? as i64;
        let (peak, cores): (Option<i64>, Option<i64>) = query
            .query_row(params![project, command.to_string(), recent], |r| {
                Ok((r.get(0)?, r.get(1)?))
            })?;
        let spare = 100 + self.settings.num("spare_memory_percent")?;
        let ram = (peak.unwrap_or(0) as u64 * spare).div_ceil(100);
        Ok(json!({"ram_mb": ram, "cores": cores}))
    }

    /// The submitter's word is final. What is learned may not ask for more than a machine has.
    fn needs(&self, request: &Value, machine: Option<&str>) -> Res<Value> {
        let project = request["project"].as_str().ok_or("project missing")?;
        let learned = self.learned_needs(project, &request["command"])?;
        let names = self.names()?;
        let mut needs = json!({});
        for (i, kind) in items(&self.config["kinds"]).enumerate() {
            let kind = kind.as_str().unwrap_or("");
            let Ok(least) = self.settings.num(&format!("default_job.{kind}")) else {
                continue;
            };
            let allowed = items(&self.state["nodes"]).filter(|node| {
                let name = node["id"].as_i64().and_then(|id| names.get(&id));
                machine.is_none() || name.map(String::as_str) == machine
            });
            let largest = allowed.filter_map(|node| node["cap"][i].as_u64()).max();
            let wanted = learned[kind].as_u64().unwrap_or(0);
            let wanted = wanted.min(largest.unwrap_or(0)).max(least);
            needs[kind] = request["needs"][kind].as_u64().unwrap_or(wanted).into();
        }
        Ok(needs)
    }

    fn vector(&self, amounts: &Value) -> Value {
        items(&self.config["kinds"])
            .map(|k| amounts[k.as_str().unwrap_or("")].as_u64().unwrap_or(0))
            .collect()
    }

    fn node(&self, request: &Value) -> Res<i64> {
        let name = request["worker"].as_str().ok_or("worker name missing")?;
        let id = self
            .db
            .query_row("SELECT id FROM nodes WHERE name = ?1", [name], |r| r.get(0));
        Ok(id.optional()?.unwrap_or(0))
    }

    /// Whether the attempt in a request is or was this machine's.
    fn has(&self, node: i64, request: &Value) -> Res<bool> {
        let (job, attempt) = (&request["job"], &request["attempt"]);
        let now = items(&self.state["alloc"])
            .filter(|a| a["spec"]["id"] == *job && a["spec"]["attempts"] == *attempt)
            .any(|a| items(&a["parts"]).any(|p| p["node"] == node));
        let before = "SELECT EXISTS (SELECT 1 FROM attempts JOIN nodes ON name = machine
            WHERE job = ?1 AND attempt = ?2 AND nodes.id = ?3)";
        let ended = params![job.as_i64(), attempt.as_i64(), node];
        Ok(now || self.db.query_row(before, ended, |r| r.get(0))?)
    }

    /// A join delayed by the network must not take back jobs the worker has started since.
    fn is_next_join(&self, node: i64, joins: Option<i64>) -> Res<bool> {
        let counted = self.db.execute(
            "UPDATE nodes SET joins = joins + 1 WHERE id = ?1 AND joins = ?2",
            params![node, joins],
        )?;
        Ok(counted == 1)
    }

    fn handle(&mut self, request: &Value) -> Res<Value> {
        let kind = request["do"].as_str().unwrap_or("");
        if matches!(kind, "renew" | "complete" | "fail" | "output") {
            let id = self.node(request)?;
            if !items(&self.state["nodes"]).any(|n| n["id"] == id) {
                return Ok(json!({"join": true}));
            }
            self.heard.insert(id, Instant::now());
        }
        let reply = match kind {
            "submit" => self.submit(request)?,
            "cancel" => {
                json!({"cancelled": self.event(json!({"type": "cancel", "job": request["job"]}), None)?})
            }
            "join" => {
                let name = request["worker"].as_str().ok_or("worker name missing")?;
                self.db.execute(
                    "INSERT INTO nodes (name) VALUES (?1) ON CONFLICT (name) DO NOTHING",
                    [name],
                )?;
                let id = self.node(request)?;
                if !self.is_next_join(id, request["joins"].as_i64())? {
                    let joins: i64 =
                        self.db
                            .query_row("SELECT joins FROM nodes WHERE id = ?1", [id], |r| {
                                r.get(0)
                            })?;
                    return Ok(json!({"joins": joins}));
                }
                let owner = request["mode"] == "ownerBusy";
                let node = json!({"id": id, "cap": self.vector(&request["capacity"]),
                    "mode": if owner { "ownerBusy" } else { "up" }});
                self.event(json!({"type": "join", "node": node}), None)?;
                self.heard.insert(id, Instant::now());
                json!({"config": self.config})
            }
            "renew" => {
                let id = self.node(request)?;
                self.event(
                    json!({"type": "renew", "node": id, "running": request["running"]}),
                    None,
                )?;
                if request["load"].is_object() {
                    self.loads.insert(id, request["load"].clone());
                }
                self.settle()?;
                return self.assigned(id);
            }
            "complete" | "fail" => {
                if !self.has(self.node(request)?, request)? {
                    return Ok(json!({"accepted": false}));
                }
                let mut event = request.clone();
                event["type"] = kind.into();
                json!({"accepted": self.event(event, None)?})
            }
            "output" => {
                if !self.has(self.node(request)?, request)? {
                    return Ok(json!({}));
                }
                if self.full.load(Ordering::Relaxed) {
                    return Ok(json!({"later": true}));
                }
                if let Err(e) = self.save_output(request) {
                    println!("output not saved: {e}");
                }
                return Ok(json!({}));
            }
            "status" => return self.status(request),
            "delivered" => {
                self.db.execute(
                    "UPDATE jobs SET delivered = 1 WHERE id = ?1",
                    [request["job"].as_i64()],
                )?;
                return Ok(json!({}));
            }
            other => return Err(format!("unknown request {other:?}").into()),
        };
        self.settle()?;
        Ok(reply)
    }

    /// Placing waiting jobs. If that fails, running jobs and other requests go on.
    fn settle(&mut self) -> Res<()> {
        let trouble = match self.place_jobs() {
            Err(e) if is_fatal(&*e) => return Err(e),
            Err(e) => e.to_string(),
            Ok(()) => String::new(),
        };
        if trouble != self.trouble && !trouble.is_empty() {
            println!("jobs cannot be placed: {trouble}");
        }
        self.trouble = trouble;
        Ok(())
    }

    fn submit(&mut self, request: &Value) -> Res<Value> {
        let key = request["request"].as_str().ok_or("request key missing")?;
        let known: Option<i64> = self
            .db
            .query_row("SELECT id FROM jobs WHERE request = ?1", [key], |r| {
                r.get(0)
            })
            .optional()?;
        if let Some(id) = known {
            return Ok(json!({"job": id}));
        }
        if items(&request["command"]).next().is_none() {
            return Err("no command given".into());
        }
        let id: i64 = self
            .db
            .query_row("SELECT coalesce(max(id), 0) + 1 FROM jobs", [], |r| {
                r.get(0)
            })?;
        let machine = request["on"].as_str();
        let needs = self.needs(request, machine)?;
        if needs["cores"].as_u64().unwrap_or(0) == 0 || needs["ram_mb"].as_u64().unwrap_or(0) == 0 {
            return Err("a job needs at least 1 core and 1 MB of memory".into());
        }
        let names = self.names()?;
        if let Some(name) = machine
            && !names.values().any(|known| known == name)
        {
            let mut known: Vec<String> = names.into_values().collect();
            known.sort();
            return Err(
                format!("no machine is called {name}; there is {}", known.join(", ")).into(),
            );
        }
        let demand = self.vector(&needs);
        let job = json!({"id": id, "demand": demand, "each": self.vector(&json!({"local": 1}))});
        let row = NewJob {
            id,
            request: key,
            submitter: request["submitter"].as_str().ok_or("submitter missing")?,
            project: request["project"].as_str().ok_or("project missing")?,
            command: &request["command"],
            source: &request["source"],
            machine,
        };
        self.event(json!({"type": "submit", "job": job}), Some(row))?;
        Ok(json!({"job": id}))
    }

    fn assigned(&self, node: i64) -> Res<Value> {
        let mut jobs = Vec::new();
        for alloc in items(&self.state["alloc"]) {
            if let Some(part) = items(&alloc["parts"]).find(|p| p["node"] == node) {
                let id = alloc["spec"]["id"].as_i64();
                let (command, project, source): (String, String, Option<String>) =
                    self.db.query_row(
                        "SELECT command, project, source FROM jobs WHERE id = ?1",
                        [id],
                        |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
                    )?;
                let command: Value = serde_json::from_str(&command)?;
                let source: Value = serde_json::from_str(source.as_deref().unwrap_or("null"))?;
                let booked: serde_json::Map<String, Value> = items(&self.config["kinds"])
                    .zip(items(&part["demand"]))
                    .filter_map(|(kind, amount)| Some((kind.as_str()?.into(), amount.clone())))
                    .collect();
                jobs.push(json!({"job": id, "attempt": alloc["spec"]["attempts"],
                    "command": command, "project": project, "source": source, "booked": booked}));
            }
        }
        Ok(json!({"jobs": jobs}))
    }

    /// Writes at the position given, so a repeated or late message changes nothing.
    fn save_output(&self, request: &Value) -> Res<()> {
        let number = |key: &str| request[key].as_u64().ok_or(format!("{key} missing"));
        let name = format!("{}-{}.log", number("job")?, number("attempt")?);
        let mut file = File::options()
            .create(true)
            .write(true)
            .truncate(false)
            .open(self.output.join(name))?;
        file.seek(SeekFrom::Start(number("at")?))?;
        let text = request["text"].as_str().ok_or("text missing")?;
        Ok(file.write_all(&wire::text_to_bytes(text))?)
    }

    /// What has changed since the request was sent, or nothing yet.
    fn news(&self, request: &Value) -> Res<Option<Value>> {
        if request["worker"].is_string() {
            let node = self.node(request)?;
            let has = |a: &&Value| items(&a["parts"]).any(|p| p["node"] == node);
            let assigned: Value = items(&self.state["alloc"])
                .filter(has)
                .map(|a| json!([a["spec"]["id"], a["spec"]["attempts"]]))
                .collect();
            let changed = assigned != request["seen"];
            return Ok(changed.then(|| json!({"seen": assigned})));
        }
        let id = request["job"].as_i64().ok_or("job missing")?;
        let mut news = self.jobs(Some(id))?.pop().ok_or("no such job")?;
        if request["key"].is_string() && request["key"] != news["key"] {
            return Err("this job is gone: the coordinator lost its database".into());
        }
        let same_attempt = news["attempt"] == request["attempt"];
        let at = request["at"].as_u64().filter(|_| same_attempt).unwrap_or(0);
        let text = match news["attempt"].as_i64() {
            Some(attempt) => self.read_output(id, attempt, at, NEWS_BYTES)?,
            None => Vec::new(),
        };
        if news["closed"] == false
            && same_attempt
            && text.is_empty()
            && news["state"] == request["state"]
        {
            return Ok(None);
        }
        news["at"] = (at + text.len() as u64).into();
        news["text"] = wire::bytes_to_text(&text).into();
        Ok(Some(news))
    }

    fn output_file(&self, job: i64, attempt: i64) -> PathBuf {
        self.output.join(format!("{job}-{attempt}.log"))
    }

    fn read_output(&self, job: i64, attempt: i64, at: u64, most: u64) -> Res<Vec<u8>> {
        let mut bytes = Vec::new();
        if let Ok(mut file) = File::open(self.output_file(job, attempt)) {
            file.seek(SeekFrom::Start(at))?;
            file.take(most).read_to_end(&mut bytes)?;
        }
        Ok(bytes)
    }

    /// Every saved output: its job, attempt and file.
    fn outputs(&self) -> Res<Vec<(i64, i64, PathBuf)>> {
        let mut found = Vec::new();
        for entry in std::fs::read_dir(&self.output)? {
            let path = entry?.path();
            let name = path.file_stem().and_then(|n| n.to_str()).unwrap_or("");
            if let Some((job, attempt)) = name.split_once('-') {
                found.push((job.parse()?, attempt.parse()?, path));
            }
        }
        Ok(found)
    }

    fn status(&self, request: &Value) -> Res<Value> {
        let mut nodes = Vec::new();
        for node in items(&self.state["nodes"]) {
            let heard = node["id"].as_i64().and_then(|id| self.heard.get(&id));
            nodes.push(
                json!({"name": self.name(&node["id"])?, "mode": node["mode"],
                "resting": items(&self.told["resting"]).any(|one| *one == node["id"]),
                "load": node["id"].as_i64().and_then(|id| self.loads.get(&id)),
                "heard_seconds_ago": heard.map(|t| t.elapsed().as_secs())}),
            );
        }
        let mut jobs = self.jobs(request["job"].as_i64())?;
        if let (Some(id), [job]) = (request["job"].as_i64(), jobs.as_mut_slice())
            && let Some(attempt) = job["attempt"].as_i64()
        {
            let path = self.output_file(id, attempt);
            if let Ok(found) = path.metadata() {
                let at = found.len().saturating_sub(TAIL_BYTES);
                let tail = self.read_output(id, attempt, at, TAIL_BYTES)?;
                job["output"] = path.display().to_string().into();
                job["tail"] = String::from_utf8_lossy(&tail).into();
            }
        }
        Ok(json!({"nodes": nodes, "jobs": jobs, "notes": self.notes()?,
            "full": self.full.load(Ordering::Relaxed)}))
    }

    fn name(&self, node: &Value) -> Res<String> {
        let name = "SELECT name FROM nodes WHERE id = ?1";
        Ok(self.db.query_row(name, [node.as_i64()], |r| r.get(0))?)
    }

    /// One job, or every open one with the last few that closed.
    fn jobs(&self, only: Option<i64>) -> Res<Vec<Value>> {
        let running: HashMap<Option<i64>, &Value> = items(&self.state["alloc"])
            .map(|a| (a["spec"]["id"].as_i64(), a))
            .collect();
        let mut query = self.db.prepare(
            "SELECT id, request, command, outcome, fails, submitter, project, source, result, delivered,
               attempts.machine, attempts.attempt, attempts.exit, how, run_ms, peak_mb, jobs.machine
             FROM jobs LEFT JOIN attempts ON job = id AND attempt =
               (SELECT max(attempt) FROM attempts WHERE job = id)
             WHERE ?1 = id OR (?1 IS NULL AND (closed IS NULL OR id IN
               (SELECT id FROM jobs WHERE closed IS NOT NULL ORDER BY closed DESC LIMIT 20)))
             ORDER BY id",
        )?;
        let mut rows = query.query([only])?;
        let mut jobs = Vec::new();
        while let Some(row) = rows.next()? {
            let id: i64 = row.get(0)?;
            let text = |i: usize| row.get::<_, Option<String>>(i);
            let number = |i: usize| row.get::<_, Option<i64>>(i);
            let parsed = |i: usize| -> Res<Value> {
                Ok(serde_json::from_str(text(i)?.as_deref().unwrap_or("null"))?)
            };
            let mut job = json!({"job": id, "key": text(1)?, "command": parsed(2)?, "state": text(3)?,
                "closed": text(3)?.is_some(), "fails": number(4)?, "submitter": text(5)?,
                "project": text(6)?, "source": parsed(7)?, "result": text(8)?,
                "delivered": number(9)? == Some(1), "machine": text(10)?, "attempt": number(11)?,
                "exit": number(12)?, "last_attempt": text(13)?, "run_ms": number(14)?,
                "peak_mb": number(15)?});
            if let Some(alloc) = running.get(&Some(id)) {
                let name = self.name(&alloc["parts"][0]["node"])?;
                job["state"] = format!("placed on {name}").into();
                job["attempt"] = alloc["spec"]["attempts"].clone();
            } else if job["closed"] == false {
                job["state"] = if items(&self.told["tooBig"]).any(|big| *big == id) {
                    let machine = text(16)?.unwrap_or("any machine".into());
                    format!("too big for {machine}").into()
                } else if items(&self.told["pausing"]).any(|one| *one == id) {
                    "waiting to try again".into()
                } else if self.told["promise"][0] == id {
                    format!("next on {}", self.name(&self.told["promise"][1])?).into()
                } else if let Some(wait) = items(&self.told["waits"]).find(|wait| wait[0] == id) {
                    let name = self.name(&wait[1])?;
                    format!("waiting for {name}, which should finish it sooner").into()
                } else {
                    "waiting".into()
                };
            }
            jobs.push(job);
        }
        Ok(jobs)
    }

    fn forget_old_history(&self) -> Res<()> {
        let cutoff =
            wire::now_ms(self.scale).saturating_sub(self.settings.num("keep_days")? * DAY_MS);
        self.db.execute(
            "DELETE FROM events WHERE now < ?1 AND json_extract(event, '$.type') = 'renew'",
            [cutoff as i64],
        )?;
        for (job, _, path) in self.outputs()? {
            still_alive()?;
            let old = "SELECT count(*) FROM jobs WHERE id = ?1 AND closed < ?2";
            if self
                .db
                .query_row(old, [job, cutoff as i64], |r| r.get::<_, i64>(0))?
                == 1
            {
                std::fs::remove_file(path)?;
            }
        }
        let old = wire::now_ms(1).saturating_sub(self.settings.num("keep_days")? * DAY_MS) / 1000;
        for (name, commit, made) in code::stored(&self.store)? {
            still_alive()?;
            if made > old {
                continue;
            }
            let needed: bool = self.db.query_row(
                "SELECT EXISTS (SELECT 1 FROM jobs WHERE closed IS NULL AND source ->> 'commit' = ?1)
                     OR EXISTS (SELECT 1 FROM jobs WHERE result = ?1 AND delivered = 0 AND result IS NOT NULL)",
                [&commit],
                |r| r.get(0),
            )?;
            if !needed {
                code::forget(&self.store, &name)?;
            }
        }
        Ok(())
    }
}

fn serve(
    stream: TcpStream,
    access: &Access,
    store: &Path,
    full: &AtomicBool,
    queue: Sender<(Value, Sender<Value>)>,
) -> Res<()> {
    stream.set_read_timeout(Some(Duration::from_secs(5)))?;
    stream.set_write_timeout(Some(Duration::from_secs(5)))?;
    let caller = access.look_up(stream.peer_addr()?.ip()).inspect_err(|e| {
        println!("a caller got no answer: {e}");
    })?;
    let mut input = BufReader::new(stream.try_clone()?);
    let request = wire::read_message(&mut input)?;
    if let Some(why) = access.refusal(&caller, &request) {
        return wire::write_message(&stream, &json!({"error": why}));
    }
    if request["do"] == "git" {
        let service = request["service"].as_str().unwrap_or("");
        if service == "receive-pack" && full.load(Ordering::Relaxed) {
            return Err("the disk is nearly full".into());
        }
        return code::serve(store, service, input);
    }
    let (sender, reply) = mpsc::channel();
    queue.send((request, sender))?;
    wire::write_message(&stream, &reply.recv()?)
}

fn is_fatal(e: &(dyn std::error::Error + Send + Sync + 'static)) -> bool {
    e.is::<Fatal>() || e.is::<rusqlite::Error>()
}

/// A broken database or clock ends the coordinator. Anything else is only this request's problem.
fn answer(result: Res<Value>) -> Res<Value> {
    match result {
        Err(e) if is_fatal(&*e) => Err(e),
        Err(e) => Ok(json!({"error": e.to_string()})),
        Ok(answer) => Ok(answer),
    }
}

/// Whether the clock has been right since this machine started. A clock that is ahead ends leases
/// early, and then a job could run twice. The kernel forgets this after hours without internet.
fn clock_was_set() -> Res<bool> {
    let asked = Command::new("timedatectl")
        .args(["show", "--property=NTPSynchronized", "--value"])
        .output()?;
    Ok(
        asked.stdout.starts_with(b"yes")
            || Path::new("/run/systemd/timesync/synchronized").exists(),
    )
}

pub fn start(settings: &Settings) -> Res<()> {
    let port = settings.text("listen")?.rsplit(':').next().unwrap_or("");
    let unit = format!("poolcoordinator-{port}.service");
    service::start(settings, &unit, &["coordinator", "here"])
}

pub fn run(settings: &Settings) -> Res<()> {
    let mut told = false;
    while !clock_was_set()? {
        if !told {
            println!("waiting for the clock to be set from the network");
            told = true;
        }
        std::thread::sleep(settings.pause());
    }
    let listen = settings.text("listen")?;
    let address = listen
        .to_socket_addrs()?
        .next()
        .ok_or("bad listen address")?;
    let access = Access::on(address.ip())?;
    let listener = TcpListener::bind(address)?;
    let mut coordinator = Coordinator::open(settings)?;
    let (sender, requests) = mpsc::channel();
    let (store, full) = (coordinator.store.clone(), coordinator.full.clone());
    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let (queue, store, full) = (sender.clone(), store.clone(), full.clone());
            let access = access.clone();
            std::thread::spawn(move || {
                let _ = serve(stream, &access, &store, &full, queue);
            });
        }
    });
    let beat = coordinator.beat()?;
    let mut ticked = Instant::now();
    let mut cleaned: Option<Instant> = None;
    let mut held: Vec<Held> = Vec::new();
    println!("coordinator ready on {}", settings.text("listen")?);
    tell_systemd("READY=1")?;
    loop {
        still_alive()?;
        if cleaned.is_none_or(|t| t.elapsed() > Duration::from_millis(DAY_MS)) {
            if let Some(e) =
                answer(coordinator.forget_old_history().map(|()| Value::Null))?["error"].as_str()
            {
                println!("old history not deleted: {e}");
            }
            cleaned = Some(Instant::now());
        }
        if ticked.elapsed() >= beat {
            if let Some(e) = answer(coordinator.tick().map(|()| Value::Null))?["error"].as_str() {
                println!("missed a beat: {e}");
            }
            ticked = Instant::now();
        }
        let mut wait = beat.saturating_sub(ticked.elapsed());
        for one in std::mem::take(&mut held) {
            let left = wire::HOLD.saturating_sub(one.since.elapsed());
            let news = match coordinator.news(&one.request).transpose() {
                None if left.is_zero() => {
                    Some(json!({"seen": one.request["seen"], "nothing": true}))
                }
                None => None,
                Some(news) => Some(answer(news)?),
            };
            if let Some(news) = news {
                let _ = one.reply.send(news);
            } else {
                wait = wait.min(left);
                held.push(one);
            }
        }
        match requests.recv_timeout(wait) {
            Ok((request, reply)) if request["do"] == "news" => held.push(Held {
                request,
                reply,
                since: Instant::now(),
            }),
            Ok((request, reply)) => {
                let _ = reply.send(answer(coordinator.handle(&request))?);
            }
            Err(RecvTimeoutError::Timeout) => {}
            Err(e) => return Err(e.into()),
        }
    }
}
