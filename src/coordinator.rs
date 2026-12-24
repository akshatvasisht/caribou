use crate::access::Access;
use crate::code;
use crate::progress::Shelf;
use crate::service::{self, still_alive, tell_systemd};
use crate::wire::{self, DAY_MS, Fatal, Res, Settings};
use rusqlite::{Connection, ErrorCode, OptionalExtension, params};
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::net::{TcpListener, TcpStream, ToSocketAddrs};
use std::os::fd::OwnedFd;
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError, Sender};
use std::time::{Duration, Instant};

const SCHEMA: &str = "
  CREATE TABLE IF NOT EXISTS state (one INTEGER PRIMARY KEY CHECK (one = 1), json TEXT NOT NULL,
    last_event INTEGER NOT NULL);
  CREATE TABLE IF NOT EXISTS events (id INTEGER PRIMARY KEY, now INTEGER NOT NULL, event TEXT NOT NULL);
  CREATE TABLE IF NOT EXISTS nodes (id INTEGER PRIMARY KEY, name TEXT UNIQUE NOT NULL,
    joins INTEGER NOT NULL DEFAULT 0);
  CREATE TABLE IF NOT EXISTS jobs (id INTEGER PRIMARY KEY, request TEXT UNIQUE NOT NULL,
    submitter TEXT NOT NULL, project TEXT NOT NULL, command TEXT NOT NULL, source TEXT, tree TEXT,
    submitted INTEGER NOT NULL, placed INTEGER, outcome TEXT, closed INTEGER,
    machine INTEGER, result TEXT, delivered INTEGER NOT NULL DEFAULT 0);
  CREATE TABLE IF NOT EXISTS attempts (job INTEGER NOT NULL, attempt INTEGER NOT NULL,
    machine INTEGER NOT NULL, ended INTEGER NOT NULL, how TEXT NOT NULL,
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
const BACKUP: &str = "pool-backup.db";
const TAIL_BYTES: u64 = 2000;
const NEWS_BYTES: u64 = 128 * 1024;

struct Kernel {
    path: PathBuf,
    process: Option<(Child, BufReader<UnixStream>)>,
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
            let (ours, theirs) = UnixStream::pair()?;
            ours.set_read_timeout(Some(KERNEL_TIMEOUT))?;
            ours.set_write_timeout(Some(KERNEL_TIMEOUT))?;
            let child = Command::new(&self.path)
                .stdin(OwnedFd::from(theirs.try_clone()?))
                .stdout(OwnedFd::from(theirs))
                .spawn()
                .map_err(|e| format!("{}: {e}", self.path.display()))?;
            self.process = Some((child, BufReader::new(ours)));
        }
        let (_, link) = self.process.as_mut().ok_or("kernel")?;
        link.get_mut().write_all(line.as_bytes())?;
        let mut reply = String::new();
        link.read_line(&mut reply)
            .map_err(|e| format!("the kernel did not answer: {e}"))?;
        Ok(serde_json::from_str(&reply)?)
    }
    fn stop(&mut self) {
        if let Some((mut child, ..)) = self.process.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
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
    shelf: Shelf,
    kernel: Kernel,
    settings: Settings,
    config: Value,
    state: Value,
    scale: u64,
    started: Instant,
    heard: HashMap<i64, Instant>,
    loads: HashMap<i64, Value>,
    /// What the kernel last said about filling: `waiting`, `resting` and `silent`.
    told: Value,
    /// Why jobs cannot be placed right now, or empty.
    trouble: String,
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

/// The files SQLite keeps for one database, the main one last.
fn files_of(name: &str) -> [String; 3] {
    ["-wal", "-shm", ""].map(|end| format!("{name}{end}"))
}

/// Opens a database, or sets it aside if it is broken.
fn open_or_set_aside(data: &Path, name: &str) -> Res<Option<Connection>> {
    let e = match use_database(&data.join(name)) {
        Ok(db) => return Ok(Some(db)),
        Err(e) => e,
    };
    let broken = [ErrorCode::DatabaseCorrupt, ErrorCode::NotADatabase];
    let code = e.downcast_ref::<rusqlite::Error>();
    let code = code.and_then(rusqlite::Error::sqlite_error_code);
    if !code.is_some_and(|c| broken.contains(&c)) {
        return Err(e);
    }
    let aside = data.join(format!("{BROKEN}{}", wire::now_ms(1)));
    println!("{name} is broken: {e}");
    std::fs::create_dir_all(&aside)?;
    for name in files_of(name) {
        let old = data.join(&name);
        if old.exists() {
            std::fs::rename(old, aside.join(name))?;
        }
    }
    Ok(None)
}

/// Puts the backup in place of a database that is gone, keeping only its history. What ran or waited may
/// have finished since, so it is closed and not run again. With no saved state every worker has to join
/// again, and joining stops its jobs.
fn restore(data: &Path, now: u64) -> Res<()> {
    if !data.join(BACKUP).exists() {
        return Ok(());
    }
    let Some(db) = open_or_set_aside(data, BACKUP)? else {
        return Ok(());
    };
    drop(db);
    let copy = "pool-restored.db";
    for name in files_of(copy).iter().chain(&files_of("pool.db")) {
        let _ = std::fs::remove_file(data.join(name));
    }
    std::fs::copy(data.join(BACKUP), data.join(copy))?;
    let db = use_database(&data.join(copy))?;
    db.execute(
        "UPDATE jobs SET closed = ?1, outcome = 'lost with the database' WHERE closed IS NULL",
        [now as i64],
    )?;
    db.execute_batch("DELETE FROM state; DELETE FROM events; PRAGMA journal_mode = DELETE")?;
    db.close().map_err(|(_, e)| e)?;
    std::fs::rename(data.join(copy), data.join("pool.db"))?;
    println!("history restored from {BACKUP}");
    Ok(())
}

fn open_database(data: &Path, now: u64) -> Res<Connection> {
    if data.join("pool.db").exists()
        && let Some(db) = open_or_set_aside(data, "pool.db")?
    {
        return Ok(db);
    }
    restore(data, now)?;
    use_database(&data.join("pool.db"))
}

/// Saves a whole copy of the database, which replaces the last one only once it is on the disk.
fn back_up(data: &Path) -> Res<()> {
    let part = data.join("pool-backup.part");
    let _ = std::fs::remove_file(&part);
    let db = Connection::open(data.join("pool.db"))?;
    db.execute("VACUUM INTO ?1", [part.to_str().ok_or("data folder name")?])?;
    File::open(&part)?.sync_all()?;
    Ok(std::fs::rename(part, data.join(BACKUP))?)
}

impl Coordinator {
    fn open(settings: &Settings) -> Res<Coordinator> {
        let data = settings.path("data")?;
        std::fs::create_dir_all(&data)?;
        let scale = settings.num("time_scale")?.max(1);
        let db = open_database(&data, wire::now_ms(scale))?;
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
        let shelf = Shelf {
            folder: output.clone(),
            reserve_mb: settings.num("disk_reserve_mb")?,
        };
        let running = items(&state["alloc"]).map(|a| &a["spec"]["id"]);
        let open: Vec<&Value> = items(&state["queue"])
            .map(|q| &q["id"])
            .chain(running)
            .collect();
        shelf.tidy(&open)?;
        let mut kernel = Kernel {
            path: settings.path("kernel")?,
            process: None,
        };
        let config = kernel.ask(&json!({"config": true}))?;
        let mut c = Coordinator {
            db,
            data,
            full: Arc::new(AtomicBool::new(false)),
            output,
            store,
            shelf,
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

    fn event(&mut self, event: Value, new_job: Option<&Value>) -> Res<bool> {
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
            if !changed {
                return Ok(false);
            }
        }

        let tx = self.db.transaction()?;
        if let Some(job) = new_job {
            tx.execute(
                "INSERT INTO jobs (id, request, submitter, project, command, source, submitted, machine, tree)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9)",
                params![
                    event["job"].as_i64(),
                    job["request"].as_str(),
                    job["submitter"].as_str(),
                    job["project"].as_str(),
                    job["command"].to_string(),
                    Some(&job["source"]).filter(|s| s.is_object()).map(Value::to_string),
                    now as i64,
                    job["on"].as_i64(),
                    job["source"]["tree"].as_str()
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
            Some("fill") => ("gave up", None),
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
                "UPDATE jobs SET result = ?2 WHERE id = ?1",
                params![event["job"].as_i64(), event["result"].as_str()],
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
                "INSERT INTO attempts VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11)",
                params![
                    job,
                    attempt,
                    node.as_i64(),
                    now as i64,
                    outcome,
                    fault,
                    number("exit"),
                    number("run_ms"),
                    number("cpu_ms"),
                    number("peak_mb"),
                    number("busy_percent")
                ],
            )?;
        }
        tx.commit()?;
        self.state = next;
        items(&reply["closed"]).for_each(|job| self.shelf.forget(job));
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
                    "the database broke, so the pool went back to its last backup, or to an empty one; \
                     delete {} to hide this",
                    path.display()
                ));
            }
        }
        Ok(notes)
    }

    fn tick(&mut self) -> Res<()> {
        self.look_at_disk()?;
        self.settle()
    }

    /// Everything the kernel needs to know to decide who goes next, and where.
    fn facts(&self) -> Res<Value> {
        let num = |key: &str| self.settings.num(key);
        let mut open = self.db.prepare(
            "WITH mine AS (SELECT id, submitter, machine, submitted, placed FROM jobs WHERE closed IS NULL)
             SELECT id, dense_rank() OVER (ORDER BY mine.submitter), coalesce(last, 0), submitted, placed, machine
             FROM mine LEFT JOIN (SELECT submitter, max(closed) AS last FROM jobs
               WHERE submitter IN (SELECT submitter FROM mine) GROUP BY submitter) AS theirs
             ON theirs.submitter = mine.submitter ORDER BY id",
        )?;
        let (mut asks, mut going) = (Vec::new(), Vec::new());
        let mut rows = open.query([])?;
        while let Some(row) = rows.next()? {
            let id: i64 = row.get(0)?;
            let number = |i: usize| row.get::<_, Option<i64>>(i);
            let mut runs = self.runs_like(id)?;
            if let Some(alloc) = items(&self.state["alloc"]).find(|a| a["spec"]["id"] == id) {
                let node = alloc["parts"][0]["node"].as_i64().unwrap_or(0);
                going.push(json!({"job": id, "who": number(1)?, "placed": number(4)?,
                    "runs": runs.remove(&node).unwrap_or_default()}));
            } else {
                asks.push(json!({"job": id, "who": number(1)?, "since": number(2)?,
                    "submitted": number(3)?, "only": number(5)?, "failures": self.failures_of(id)?,
                    "erred": self.erred(id)?, "runs": runs.into_iter().collect::<Vec<_>>()}));
            }
        }
        let mut seen = Vec::new();
        for id in items(&self.state["nodes"]).filter_map(|node| node["id"].as_i64()) {
            let heard = self.heard.get(&id).unwrap_or(&self.started);
            let load = self.loads.get(&id).unwrap_or(&Value::Null);
            seen.push(
                json!({"node": id, "quiet": heard.elapsed().as_millis() as u64 * self.scale,
                "busy": load["busy_percent"].as_u64().unwrap_or(0),
                "ram": load["ram_free_mb"], "disk": load["disk_free_mb"]}),
            );
        }
        let beat = self.config["heartbeat"].as_u64().ok_or("kernel config")?;
        Ok(
            json!({"asks": asks, "going": going, "seen": seen, "trouble": self.machines_in_trouble()?,
            "now": self.clock()?, "step": num("load_step_percent")?.max(1),
            "silence": num("suspect_after_heartbeats")? * beat,
            "leastDisk": num("disk_reserve_mb")?, "patience": num("hold_after_minutes")? * 60 * 1000,
            "pause": num("retry_after_seconds")? * 1000, "tooMany": num("give_up_after")?,
            "mostLost": num("give_up_after_lost")?, "rest": num("machine_rest_minutes")? * 60 * 1000}),
        )
    }

    /// Where and when a job's attempts failed or were lost.
    fn failures_of(&self, job: i64) -> Res<Vec<Value>> {
        let mut query = self.db.prepare(
            "SELECT machine, ended, fault = 'lost' FROM attempts
             WHERE job = ?1 AND fault IN ('unknown', 'lost')",
        )?;
        let rows = query.query_map([job], |r| {
            let (node, time, lost): (i64, i64, bool) = (r.get(0)?, r.get(1)?, r.get(2)?);
            Ok(json!({"node": node, "time": time, "lost": lost}))
        })?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    /// Machines where the same code and command exited with an error and never finished well.
    fn erred(&self, job: i64) -> Res<Vec<i64>> {
        let mut query = self.db.prepare(
            "SELECT attempts.machine FROM jobs AS this JOIN jobs AS other
               ON other.tree = this.tree AND other.command = this.command AND other.project = this.project
             JOIN attempts ON job = other.id WHERE this.id = ?1 GROUP BY attempts.machine
             HAVING max(how = 'failed') AND NOT max(how = 'completed')",
        )?;
        let rows = query.query_map([job], |r| r.get(0))?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    /// For each machine, how many different jobs went wrong there since one last finished well. An
    /// error exit counts only if the same code and command finished well on another machine.
    fn machines_in_trouble(&self) -> Res<Vec<(i64, (i64, i64))>> {
        let mut query = self.db.prepare(
            "SELECT nodes.id, count(DISTINCT job), max(ended) FROM nodes JOIN attempts AS bad ON machine = nodes.id
             WHERE ended > (SELECT coalesce(max(ended), 0) FROM attempts
               WHERE machine = nodes.id AND how = 'completed')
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

    /// How long the last completed runs of the same command in the same project took, sorted, for
    /// each machine where the command itself ended. One that continued from saved progress has no time.
    fn runs_like(&self, job: i64) -> Res<HashMap<i64, Vec<u64>>> {
        let most = self.settings.num("recent_runs")?;
        let mut query = self.db.prepare(
            "SELECT machine, how = 'completed', run_ms FROM (SELECT id FROM jobs WHERE (project, command) =
               (SELECT project, command FROM jobs WHERE id = ?1) ORDER BY id DESC LIMIT ?2)
             JOIN attempts ON job = id WHERE fault = 'job' AND (how <> 'completed' OR run_ms IS NOT NULL)
             ORDER BY job DESC",
        )?;
        let limit = most * 2 * items(&self.state["nodes"]).count() as u64;
        let mut runs: HashMap<i64, Vec<u64>> = HashMap::new();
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

    /// What the last runs of a command used, with some spare memory.
    fn used_before(&self, request: &Value) -> Res<Value> {
        let mut query = self.db.prepare(
            "SELECT max(peak_mb), max((cpu_ms + run_ms - 1) / max(run_ms, 1)) FROM
               (SELECT id FROM jobs WHERE project = ?1 AND command = ?2 ORDER BY id DESC LIMIT ?3)
             JOIN attempts ON job = id",
        )?;
        let recent = self.settings.num("recent_runs")? as i64;
        let command = request["command"].to_string();
        let (peak, cores): (Option<i64>, Option<i64>) = query
            .query_row(params![request["project"].as_str(), command, recent], |r| {
                Ok((r.get(0)?, r.get(1)?))
            })?;
        let spare = 100 + self.settings.num("spare_memory_percent")?;
        let ram = (peak.unwrap_or(0) as u64 * spare).div_ceil(100);
        Ok(json!({"ram_mb": ram, "cores": cores}))
    }

    fn vector(&self, amounts: &Value) -> Value {
        items(&self.config["kinds"])
            .map(|k| amounts[k.as_str().unwrap_or("")].as_u64().unwrap_or(0))
            .collect()
    }

    fn node(&self, name: &Value) -> Res<Option<i64>> {
        let name = name.as_str().ok_or("machine name missing")?;
        let id = "SELECT id FROM nodes WHERE name = ?1";
        Ok(self.db.query_row(id, [name], |r| r.get(0)).optional()?)
    }

    fn in_pool(&self, node: i64) -> bool {
        items(&self.state["nodes"]).any(|n| n["id"] == node)
    }

    /// The jobs placed on a machine, each with what it was given there.
    fn on(&self, node: i64) -> impl Iterator<Item = (&Value, &Value)> {
        items(&self.state["alloc"]).filter_map(move |alloc| {
            let part = items(&alloc["parts"]).find(|p| p["node"] == node)?;
            Some((&alloc["spec"], part))
        })
    }

    fn has_now(&self, node: i64, request: &Value) -> bool {
        self.on(node)
            .any(|(spec, _)| spec["id"] == request["job"] && spec["attempts"] == request["attempt"])
    }

    /// Whether the attempt in a request is or was this machine's.
    fn has(&self, node: i64, request: &Value) -> Res<bool> {
        let (job, attempt) = (&request["job"], &request["attempt"]);
        let before = "SELECT EXISTS (SELECT 1 FROM attempts
            WHERE job = ?1 AND attempt = ?2 AND machine = ?3)";
        let ended = params![job.as_i64(), attempt.as_i64(), node];
        Ok(self.has_now(node, request) || self.db.query_row(before, ended, |r| r.get(0))?)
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
        let mut worker = 0;
        if matches!(kind, "renew" | "complete" | "fail" | "output") {
            worker = self.node(&request["worker"])?.unwrap_or(0);
            if !self.in_pool(worker) {
                return Ok(json!({"join": true}));
            }
            self.heard.insert(worker, Instant::now());
        }
        let reply = match kind {
            "submit" => self.submit(request)?,
            "cancel" => {
                json!({"cancelled": self.event(json!({"type": "cancel", "job": request["job"]}), None)?})
            }
            "join" => {
                let (id, joins): (i64, i64) = self.db.query_row(
                    "INSERT INTO nodes (name) VALUES (?1) ON CONFLICT (name) DO UPDATE SET name = name
                     RETURNING id, joins",
                    [request["worker"].as_str().ok_or("worker name missing")?],
                    |r| Ok((r.get(0)?, r.get(1)?)),
                )?;
                if !self.is_next_join(id, request["joins"].as_i64())? {
                    return Ok(json!({"joins": joins}));
                }
                let owner = request["mode"] == "ownerBusy";
                let node = json!({"id": id, "cap": self.vector(&request["capacity"]),
                    "mode": if owner { "ownerBusy" } else { "up" }});
                self.event(json!({"type": "join", "node": node}), None)?;
                self.heard.insert(id, Instant::now());
                json!({"config": self.config})
            }
            "forget" => {
                let name = request["machine"].clone();
                let Some(id) = self.node(&name)?.filter(|id| self.in_pool(*id)) else {
                    return Err(format!("no machine {name} is in the pool").into());
                };
                self.event(json!({"type": "leave", "node": id}), None)?;
                if self.in_pool(id) {
                    let minutes = self.config["coordinatorLease"].as_u64().unwrap_or(0) / 60_000;
                    return Err(format!(
                        "{name} still has jobs, which may be running there. If it is gone, they are taken \
                         back within {minutes} minutes of its last heartbeat: try again then"
                    )
                    .into());
                }
                json!({})
            }
            "renew" => {
                let event = json!({"type": "renew", "node": worker, "running": request["running"]});
                self.event(event, None)?;
                if request["load"].is_object() {
                    self.loads.insert(worker, request["load"].clone());
                }
                self.settle()?;
                return self.assigned(worker);
            }
            "complete" | "fail" => {
                if !self.has(worker, request)? {
                    return Ok(json!({"accepted": false}));
                }
                let mut event = request.clone();
                event["type"] = kind.into();
                json!({"accepted": self.event(event, None)?})
            }
            "output" => {
                if self.has(worker, request)? {
                    if self.full.load(Ordering::Relaxed) {
                        return Ok(json!({"later": true}));
                    }
                    if let Err(e) = self.save_output(request) {
                        println!("output not saved: {e}");
                    }
                }
                return Ok(json!({}));
            }
            "save" => {
                let node = self.node(&request["worker"])?.unwrap_or(0);
                let current = self.has_now(node, request);
                if current {
                    let part = request["part"].as_str().ok_or("part missing")?;
                    self.shelf.keep(&request["job"], part.as_ref())?;
                }
                return Ok(json!({"saved": current}));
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
        let facts = self.facts();
        let filled = facts.and_then(|f| self.event(json!({"type": "fill", "facts": f}), None));
        let trouble = match filled {
            Err(e) if is_fatal(&*e) => return Err(e),
            Err(e) => e.to_string(),
            Ok(_) => String::new(),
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
        for key in ["submitter", "project"] {
            request[key].as_str().ok_or(format!("{key} missing"))?;
        }
        let mut request = request.clone();
        if request["on"].is_string() {
            let Some(machine) = self.node(&request["on"])? else {
                let known = "SELECT coalesce(group_concat(name, ', '), 'none') FROM (SELECT name FROM nodes ORDER BY name)";
                let known: String = self.db.query_row(known, [], |r| r.get(0))?;
                let name = &request["on"];
                return Err(format!("no machine is called {name}; there is {known}").into());
            };
            request["on"] = machine.into();
        }
        let kinds = items(&self.config["kinds"]).filter_map(Value::as_str);
        let given: Vec<Option<u64>> = kinds.map(|k| request["needs"][k].as_u64()).collect();
        let wish = json!({"given": given, "only": request["on"],
            "least": self.vector(self.settings.default_job()),
            "learned": self.vector(&self.used_before(&request)?),
            "each": self.vector(&json!({"local": 1}))});
        let event = json!({"type": "submit", "job": id, "wish": wish});
        self.event(event, Some(&request))?;
        Ok(json!({"job": id}))
    }

    fn assigned(&self, node: i64) -> Res<Value> {
        let mut jobs = Vec::new();
        for (spec, part) in self.on(node) {
            let (command, project, source): (String, String, Option<String>) = self.db.query_row(
                "SELECT command, project, source FROM jobs WHERE id = ?1",
                [spec["id"].as_i64()],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )?;
            let command: Value = serde_json::from_str(&command)?;
            let source: Value = serde_json::from_str(source.as_deref().unwrap_or("null"))?;
            let booked: serde_json::Map<String, Value> = items(&self.config["kinds"])
                .zip(items(&part["demand"]))
                .filter_map(|(kind, amount)| Some((kind.as_str()?.into(), amount.clone())))
                .collect();
            jobs.push(json!({"job": spec["id"], "attempt": spec["attempts"],
                "command": command, "project": project, "source": source, "booked": booked}));
        }
        Ok(json!({"jobs": jobs}))
    }

    /// Writes at the position given, so a repeated or late message changes nothing.
    fn save_output(&self, request: &Value) -> Res<()> {
        let number = |key: &str| request[key].as_i64().ok_or(format!("{key} missing"));
        let mut file = File::options()
            .create(true)
            .write(true)
            .truncate(false)
            .open(self.output_file(number("job")?, number("attempt")?))?;
        file.seek(SeekFrom::Start(number("at")? as u64))?;
        let text = request["text"].as_str().ok_or("text missing")?;
        Ok(file.write_all(&wire::text_to_bytes(text))?)
    }

    /// What has changed since the request was sent, or nothing yet.
    fn news(&self, request: &Value) -> Res<Option<Value>> {
        if request["worker"].is_string() {
            let node = self.node(&request["worker"])?.unwrap_or(0);
            let assigned: Value = self
                .on(node)
                .map(|(spec, _)| json!([spec["id"], spec["attempts"]]))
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
            let id = node["id"].as_i64().unwrap_or(0);
            let told = |what: &str| items(&self.told[what]).any(|one| *one == id);
            let quiet = node["mode"] == "up" && told("silent");
            nodes.push(
                json!({"name": self.name(&node["id"])?, "resting": told("resting"),
                "mode": if quiet { "suspect".into() } else { node["mode"].clone() },
                "load": self.loads.get(&id),
                "heard_seconds_ago": self.heard.get(&id).map(|t| t.elapsed().as_secs())}),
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
            "SELECT id, request, command, outcome,
               (SELECT count(*) FROM attempts WHERE job = id AND fault = 'unknown'), submitter, project, source, result, delivered,
               (SELECT name FROM nodes WHERE nodes.id = attempts.machine), attempts.attempt, attempts.exit,
               how, run_ms, peak_mb, (SELECT name FROM nodes WHERE nodes.id = jobs.machine), jobs.machine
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
                let mut waiting = items(&self.told["waiting"]);
                let why = waiting.find(|w| w[0] == id).map_or(&Value::Null, |w| &w[1]);
                job["state"] = match why[0].as_str() {
                    Some("tooBig") => match text(16)? {
                        None => "too big for any machine".into(),
                        Some(name) if number(17)?.is_some_and(|id| self.in_pool(id)) => {
                            format!("too big for {name}")
                        }
                        Some(name) => format!("waiting for {name}, which is not in the pool"),
                    },
                    Some("pausing") => "waiting to try again".into(),
                    Some("next") => format!("next on {}", self.name(&why[1])?),
                    Some("behind") => {
                        let name = self.name(&why[1])?;
                        format!("waiting for {name}, which should finish it sooner")
                    }
                    _ => "waiting".into(),
                }
                .into();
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
            let old = "SELECT EXISTS (SELECT 1 FROM jobs WHERE id = ?1 AND closed < ?2)";
            let old: bool = self.db.query_row(old, [job, cutoff as i64], |r| r.get(0))?;
            if old {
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
    (store, shelf): (&Path, &Shelf),
    full: &AtomicBool,
    queue: Sender<(Value, Sender<Value>)>,
) -> Res<()> {
    stream.set_read_timeout(Some(Duration::from_secs(5)))?;
    stream.set_write_timeout(Some(Duration::from_secs(5)))?;
    let caller = access.look_up(stream.peer_addr()?.ip()).inspect_err(|e| {
        println!("a caller got no answer: {e}");
    })?;
    let mut input = BufReader::new(stream.try_clone()?);
    let mut request = wire::read_message(&mut input)?;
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
    if request["do"] == "load" {
        return shelf.send(&request, &stream);
    }
    let mut part = None;
    if request["do"] == "save" {
        let received = shelf.receive(&request, &mut input)?;
        request["part"] = received.to_str().ok_or("data folder name")?.into();
        part = Some(received);
    }
    let (sender, reply) = mpsc::channel();
    queue.send((request, sender))?;
    let reply = reply.recv()?;
    if let Some(part) = part {
        let _ = std::fs::remove_file(part);
    }
    wire::write_message(&stream, &reply)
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

/// Goes on after anything that is not a broken database or clock.
fn survive(what: &str, done: Res<()>) -> Res<()> {
    match done {
        Err(e) if !is_fatal(&*e) => {
            println!("{what}: {e}");
            Ok(())
        }
        done => done,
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
        wire::say_once(
            &mut told,
            "waiting for the clock to be set from the network",
        );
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
    let shelf = coordinator.shelf.clone();
    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let (queue, store, full) = (sender.clone(), store.clone(), full.clone());
            let (access, shelf) = (access.clone(), shelf.clone());
            std::thread::spawn(move || {
                let _ = serve(stream, &access, (&store, &shelf), &full, queue);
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
            survive("old history not deleted", coordinator.forget_old_history())?;
            if !coordinator.full.load(Ordering::Relaxed) {
                let data = coordinator.data.clone();
                std::thread::spawn(move || {
                    if let Err(e) = back_up(&data) {
                        println!("the database was not backed up: {e}");
                    }
                });
            }
            cleaned = Some(Instant::now());
        }
        if ticked.elapsed() >= beat {
            survive("missed a beat", coordinator.tick())?;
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
