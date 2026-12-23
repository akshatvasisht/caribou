use crate::wire::{self, Fatal, Res, Settings};
use rusqlite::{Connection, OptionalExtension, params};
use serde_json::{Value, json};
use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::net::{TcpListener, TcpStream, ToSocketAddrs};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::mpsc::{self, RecvTimeoutError, Sender};
use std::time::{Duration, Instant};

const SCHEMA: &str = "
  CREATE TABLE IF NOT EXISTS state (one INTEGER PRIMARY KEY CHECK (one = 1), json TEXT NOT NULL,
    last_event INTEGER NOT NULL);
  CREATE TABLE IF NOT EXISTS events (id INTEGER PRIMARY KEY, now INTEGER NOT NULL, event TEXT NOT NULL);
  CREATE TABLE IF NOT EXISTS nodes (id INTEGER PRIMARY KEY, name TEXT UNIQUE NOT NULL,
    joins INTEGER NOT NULL DEFAULT 0);
  CREATE TABLE IF NOT EXISTS jobs (id INTEGER PRIMARY KEY, request TEXT UNIQUE NOT NULL,
    submitter TEXT NOT NULL, project TEXT NOT NULL, command TEXT NOT NULL, submitted INTEGER NOT NULL,
    fails INTEGER NOT NULL DEFAULT 0, outcome TEXT, closed INTEGER, exit INTEGER, machine TEXT);
  CREATE INDEX IF NOT EXISTS jobs_closed ON jobs (closed);
  CREATE INDEX IF NOT EXISTS jobs_turns ON jobs (submitter, closed);";

const TAIL_BYTES: u64 = 2000;
const DAY_MS: u64 = 24 * 60 * 60 * 1000;

struct Kernel {
    path: PathBuf,
    process: Option<(Child, ChildStdin, BufReader<ChildStdout>)>,
}

impl Kernel {
    fn ask(&mut self, request: &Value) -> Res<Value> {
        let line = format!("{request}\n");
        let reply = self.exchange(&line).or_else(|_| {
            self.stop();
            self.exchange(&line)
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
            let output = BufReader::new(child.stdout.take().ok_or("kernel stdout")?);
            self.process = Some((child, input, output));
        }
        let (_, input, output) = self.process.as_mut().ok_or("kernel")?;
        input.write_all(line.as_bytes())?;
        let mut reply = String::new();
        output.read_line(&mut reply)?;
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
}

struct Coordinator {
    db: Connection,
    output: PathBuf,
    kernel: Kernel,
    settings: Settings,
    config: Value,
    state: Value,
    scale: u64,
    started: Instant,
    heard: HashMap<i64, Instant>,
}

fn items(v: &Value) -> impl Iterator<Item = &Value> {
    v.as_array().into_iter().flatten()
}

fn same(a: &Value, b: &Value) -> bool {
    ["nodes", "queue", "alloc", "done"]
        .iter()
        .all(|k| a[k] == b[k])
}

fn could_run(node: &Value, job: &Value) -> bool {
    items(&node["cap"])
        .zip(items(&job["demand"]).zip(items(&job["each"])))
        .all(|(cap, (demand, each))| cap.as_u64() >= demand.as_u64().max(each.as_u64()))
}

impl Coordinator {
    fn open(settings: &Settings) -> Res<Coordinator> {
        let data = settings.path("data")?;
        std::fs::create_dir_all(&data)?;
        let db = Connection::open(data.join("pool.db"))?;
        db.pragma_update(None, "journal_mode", "WAL")?;
        db.pragma_update(None, "synchronous", "FULL")?;
        db.execute_batch(SCHEMA)?;
        let saved: Option<String> = db
            .query_row("SELECT json FROM state", [], |r| r.get(0))
            .optional()?;
        let output = data.join("job-output");
        if saved.is_none() && output.exists() {
            let old = data.join(format!("job-output-until-{}", wire::now_ms(1)));
            std::fs::rename(&output, old)?;
        }
        std::fs::create_dir_all(&output)?;
        let state = saved.map_or(Ok(Value::Null), |s| serde_json::from_str(&s))?;
        let mut kernel = Kernel {
            path: settings.path("kernel")?,
            process: None,
        };
        let config = kernel.ask(&json!({"config": true}))?;
        let scale = settings.num("time_scale")?.max(1);
        let c = Coordinator {
            db,
            output,
            kernel,
            settings: settings.clone(),
            config,
            state,
            scale,
            started: Instant::now(),
            heard: HashMap::new(),
        };
        c.clock()?;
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
        if event["type"] == "fill" && !changed {
            return Ok(false);
        }
        let closed_before = items(&self.state["done"]).count();
        let newly_closed = items(&next["done"]).count().saturating_sub(closed_before);

        let tx = self.db.transaction()?;
        if let Some(job) = new_job {
            tx.execute(
                "INSERT INTO jobs (id, request, submitter, project, command, submitted) VALUES (?1, ?2, ?3, ?4, ?5, ?6)",
                params![job.id, job.request, job.submitter, job.project, job.command.to_string(), now as i64],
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
        for id in items(&next["done"]).take(newly_closed) {
            let outcome = match event["type"].as_str() {
                Some("complete") if event["out_of_memory"] == true => "out of memory",
                Some("complete") if event["exit"] == 0 => "completed",
                Some("complete") => "failed",
                _ => "cancelled",
            };
            tx.execute(
                "UPDATE jobs SET closed = ?2, outcome = CASE WHEN ?3 = 'cancelled' AND fails >= ?4
                   THEN 'gave up' ELSE ?3 END WHERE id = ?1",
                params![
                    id.as_i64(),
                    now as i64,
                    outcome,
                    self.settings.num("give_up_after")? as i64
                ],
            )?;
        }
        if changed && matches!(event["type"].as_str(), Some("complete" | "fail")) {
            tx.execute(
                "UPDATE jobs SET exit = ?2, fails = fails + ?3, machine = ?4 WHERE id = ?1",
                params![
                    event["job"].as_i64(),
                    event["exit"].as_i64(),
                    i64::from(event["exit"].is_i64() && event["type"] == "fail"),
                    event["worker"].as_str()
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

    fn tick(&mut self) -> Res<()> {
        self.event(json!({"type": "tick"}), None)?;
        let limit = self.beat()? * self.settings.num("suspect_after_heartbeats")? as u32;
        let last_heard = |node: &Value| {
            node.as_i64()
                .and_then(|id| self.heard.get(&id))
                .unwrap_or(&self.started)
        };
        let silent: Vec<Value> = self
            .up()
            .into_iter()
            .map(|node| node["id"].clone())
            .filter(|id| last_heard(id).elapsed() > limit)
            .collect();
        for id in silent {
            self.event(json!({"type": "suspect", "node": id}), None)?;
        }
        self.settle()
    }

    fn settle(&mut self) -> Res<()> {
        let limit = self.settings.num("give_up_after")? as i64;
        let hopeless: Vec<i64> = self
            .db
            .prepare("SELECT id FROM jobs WHERE closed IS NULL AND fails >= ?1")?
            .query_map([limit], |r| r.get(0))?
            .collect::<Result<_, _>>()?;
        for id in hopeless {
            self.event(json!({"type": "cancel", "job": id}), None)?;
        }
        loop {
            let plan = self.plan()?;
            if plan.is_empty() || !self.event(json!({"type": "fill", "plan": plan}), None)? {
                return Ok(());
            }
        }
    }

    fn oldest_first(&self) -> Vec<&Value> {
        let mut queue: Vec<&Value> = items(&self.state["queue"]).collect();
        queue.sort_by_key(|job| job["id"].as_i64());
        queue
    }

    /// Submitters take turns: fewest jobs placed or already ahead, then whose last job closed longest ago.
    fn in_turn(&self) -> Res<Vec<&Value>> {
        let submitters: HashMap<i64, String> = self
            .db
            .prepare("SELECT id, submitter FROM jobs WHERE closed IS NULL")?
            .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))?
            .collect::<Result<_, _>>()?;
        let last_closed: HashMap<String, Option<i64>> = self
            .db
            .prepare(
                "SELECT submitter, max(closed) FROM jobs WHERE submitter IN
                   (SELECT submitter FROM jobs WHERE closed IS NULL) GROUP BY submitter",
            )?
            .query_map([], |r| Ok((r.get(0)?, r.get(1)?)))?
            .collect::<Result<_, _>>()?;
        let mut turns: HashMap<Option<&String>, usize> = HashMap::new();
        let mut turn = |job: &Value| {
            let submitter = job["id"].as_i64().and_then(|id| submitters.get(&id));
            let taken = turns.entry(submitter).or_default();
            *taken += 1;
            (*taken, submitter.and_then(|name| last_closed.get(name)))
        };
        for placed in items(&self.state["alloc"]) {
            turn(&placed["spec"]);
        }
        let mut queue = self.oldest_first();
        queue.sort_by_cached_key(|job| turn(job));
        Ok(queue)
    }

    fn up(&self) -> Vec<&Value> {
        let mut up: Vec<&Value> = items(&self.state["nodes"])
            .filter(|n| n["mode"] == "up")
            .collect();
        up.sort_by_key(|node| node["id"].as_i64());
        up
    }

    /// Machines without a GPU come first for a job that needs none.
    fn preferred(&self, job: &Value) -> Vec<&Value> {
        let gpu = items(&self.config["kinds"]).position(|kind| kind == "vram_mb");
        let has = |amounts: &Value| gpu.is_some_and(|i| amounts[i].as_u64() > Some(0));
        let mut up = self.up();
        up.sort_by_key(|node| !has(&job["demand"]) && has(&node["cap"]));
        up
    }

    /// The longest-waiting job that is overdue, and the machine kept clear until it can start.
    fn hold(&self) -> Res<Option<(&Value, &Value)>> {
        let patience = self.settings.num("hold_after_minutes")? * 60 * 1000;
        let cutoff = self.clock()?.saturating_sub(patience);
        for job in self.oldest_first() {
            let submitted: i64 = self.db.query_row(
                "SELECT submitted FROM jobs WHERE id = ?1",
                [job["id"].as_i64()],
                |r| r.get(0),
            )?;
            if submitted as u64 > cutoff {
                break;
            }
            if let Some(node) = self
                .preferred(job)
                .into_iter()
                .find(|node| could_run(node, job))
            {
                return Ok(Some((&job["id"], &node["id"])));
            }
        }
        Ok(None)
    }

    fn plan(&self) -> Res<Vec<Value>> {
        let hold = self.hold()?;
        let plan = self.in_turn()?.into_iter().map(|job| {
            let open = self
                .preferred(job)
                .into_iter()
                .map(|node| &node["id"])
                .filter(|node| {
                    hold.is_none_or(|(held_for, held)| *node != held || job["id"] == *held_for)
                });
            json!([job["id"], open.collect::<Vec<_>>()])
        });
        Ok(plan.filter(|entry| entry[1] != json!([])).collect())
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
                let node =
                    json!({"id": id, "cap": self.vector(&request["capacity"]), "mode": "up"});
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
                self.settle()?;
                return self.assigned(id);
            }
            "complete" | "fail" => {
                let mut event = request.clone();
                event["type"] = kind.into();
                json!({"accepted": self.event(event, None)?})
            }
            "output" => {
                if let Err(e) = self.save_output(request) {
                    println!("output not saved: {e}");
                }
                return Ok(json!({}));
            }
            "status" => return self.status(request),
            other => return Err(format!("unknown request {other:?}").into()),
        };
        self.settle()?;
        Ok(reply)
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
        let needs = &request["needs"];
        if needs["cores"].as_u64().unwrap_or(0) == 0 || needs["ram_mb"].as_u64().unwrap_or(0) == 0 {
            return Err("a job needs at least 1 core and 1 MB of memory".into());
        }
        let demand = self.vector(needs);
        let job = json!({"id": id, "demand": demand, "each": self.vector(&json!({"local": 1}))});
        let row = NewJob {
            id,
            request: key,
            submitter: request["submitter"].as_str().ok_or("submitter missing")?,
            project: request["project"].as_str().ok_or("project missing")?,
            command: &request["command"],
        };
        self.event(json!({"type": "submit", "job": job}), Some(row))?;
        Ok(json!({"job": id}))
    }

    fn assigned(&self, node: i64) -> Res<Value> {
        let mut jobs = Vec::new();
        for alloc in items(&self.state["alloc"]) {
            if let Some(part) = items(&alloc["parts"]).find(|p| p["node"] == node) {
                let id = alloc["spec"]["id"].as_i64();
                let command: String =
                    self.db
                        .query_row("SELECT command FROM jobs WHERE id = ?1", [id], |r| r.get(0))?;
                let command: Value = serde_json::from_str(&command)?;
                let booked: serde_json::Map<String, Value> = items(&self.config["kinds"])
                    .zip(items(&part["demand"]))
                    .filter_map(|(kind, amount)| Some((kind.as_str()?.into(), amount.clone())))
                    .collect();
                jobs.push(json!({"job": id, "attempt": alloc["spec"]["attempts"],
                    "command": command, "booked": booked}));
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

    fn latest_output(&self, job: i64) -> Res<Option<(String, String)>> {
        let outputs = self.outputs()?.into_iter().filter(|(j, ..)| *j == job);
        let Some((.., path)) = outputs.max_by_key(|(_, attempt, _)| *attempt) else {
            return Ok(None);
        };
        let mut file = File::open(&path)?;
        let size = file.metadata()?.len();
        file.seek(SeekFrom::Start(size.saturating_sub(TAIL_BYTES)))?;
        let mut bytes = Vec::new();
        file.take(TAIL_BYTES).read_to_end(&mut bytes)?;
        let tail = String::from_utf8_lossy(&bytes).into_owned();
        Ok(Some((path.display().to_string(), tail)))
    }

    fn status(&self, request: &Value) -> Res<Value> {
        let mut nodes = Vec::new();
        let mut names: HashMap<i64, String> = HashMap::new();
        for node in items(&self.state["nodes"]) {
            let id = node["id"].as_i64().unwrap_or(0);
            let name: String =
                self.db
                    .query_row("SELECT name FROM nodes WHERE id = ?1", [id], |r| r.get(0))?;
            let heard = self.heard.get(&id).map(|t| t.elapsed().as_secs());
            nodes.push(json!({"name": name, "mode": node["mode"], "heard_seconds_ago": heard}));
            names.insert(id, name);
        }
        let mut waiting = HashMap::new();
        for q in items(&self.state["queue"]) {
            waiting.insert(q["id"].as_i64().unwrap_or(0), q);
        }
        let hold = self.hold()?;
        let mut running = HashMap::new();
        for a in items(&self.state["alloc"]) {
            let node = a["parts"][0]["node"].as_i64().unwrap_or(0);
            running.insert(
                a["spec"]["id"].as_i64().unwrap_or(0),
                (node, a["spec"]["attempts"].clone()),
            );
        }
        let mut query = self.db.prepare(
            "SELECT id, command, outcome, exit, fails, submitter, project, machine FROM jobs
             WHERE ?1 = id OR (?1 IS NULL AND (closed IS NULL OR id IN
               (SELECT id FROM jobs WHERE closed IS NOT NULL ORDER BY closed DESC LIMIT 20)))
             ORDER BY id",
        )?;
        let mut rows = query.query([request["job"].as_i64()])?;
        let mut jobs = Vec::new();
        while let Some(row) = rows.next()? {
            let id: i64 = row.get(0)?;
            let command: Value = serde_json::from_str(&row.get::<_, String>(1)?)?;
            let outcome: Option<String> = row.get(2)?;
            let mut job = json!({"job": id, "command": command, "state": outcome,
                "exit": row.get::<_, Option<i64>>(3)?, "fails": row.get::<_, i64>(4)?,
                "submitter": row.get::<_, String>(5)?, "project": row.get::<_, String>(6)?,
                "machine": row.get::<_, Option<String>>(7)?});
            if request["job"] == id
                && let Some((path, tail)) = self.latest_output(id)?
            {
                job["output"] = path.into();
                job["tail"] = tail.into();
            }
            if let Some((node, attempt)) = running.get(&id) {
                job["state"] =
                    format!("placed on {}", names.get(node).map_or("", String::as_str)).into();
                job["attempt"] = attempt.clone();
            } else if let Some(spec) = waiting.get(&id) {
                let mut machines = items(&self.state["nodes"]).peekable();
                let too_big = machines.peek().is_some() && !machines.any(|n| could_run(n, spec));
                job["state"] = match hold {
                    _ if too_big => "too big for any machine".into(),
                    Some((held_for, node)) if *held_for == id => {
                        let node = node.as_i64().unwrap_or(0);
                        format!("next on {}", names.get(&node).map_or("", String::as_str)).into()
                    }
                    _ => "waiting".into(),
                };
                job["attempt"] = spec["attempts"].clone();
            }
            jobs.push(job);
        }
        Ok(json!({"nodes": nodes, "jobs": jobs}))
    }

    fn forget_old_history(&self) -> Res<()> {
        let cutoff =
            wire::now_ms(self.scale).saturating_sub(self.settings.num("keep_days")? * DAY_MS);
        self.db.execute(
            "DELETE FROM events WHERE now < ?1 AND json_extract(event, '$.type') IN ('renew', 'tick')",
            [cutoff as i64],
        )?;
        for (job, _, path) in self.outputs()? {
            let old = "SELECT count(*) FROM jobs WHERE id = ?1 AND closed < ?2";
            if self
                .db
                .query_row(old, [job, cutoff as i64], |r| r.get::<_, i64>(0))?
                == 1
            {
                std::fs::remove_file(path)?;
            }
        }
        Ok(())
    }
}

fn serve(stream: TcpStream, queue: Sender<(Value, Sender<Value>)>) -> Res<()> {
    stream.set_read_timeout(Some(Duration::from_secs(5)))?;
    stream.set_write_timeout(Some(Duration::from_secs(5)))?;
    let request = wire::read_message(&stream)?;
    let (sender, reply) = mpsc::channel();
    queue.send((request, sender))?;
    wire::write_message(&stream, &reply.recv()?)
}

pub fn run(settings: &Settings) -> Res<()> {
    let listen = settings.text("listen")?;
    if !listen.to_socket_addrs()?.all(|a| a.ip().is_loopback()) {
        return Err(
            "listen must be a local address until callers are checked with Tailscale".into(),
        );
    }
    let listener = TcpListener::bind(listen)?;
    let mut coordinator = Coordinator::open(settings)?;
    let (sender, requests) = mpsc::channel();
    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let queue = sender.clone();
            std::thread::spawn(move || {
                let _ = serve(stream, queue);
            });
        }
    });
    let beat = coordinator.beat()?;
    let mut ticked = Instant::now();
    let mut cleaned: Option<Instant> = None;
    println!("coordinator ready on {}", settings.text("listen")?);
    loop {
        if cleaned.is_none_or(|t| t.elapsed() > Duration::from_millis(DAY_MS)) {
            coordinator.forget_old_history()?;
            cleaned = Some(Instant::now());
        }
        if ticked.elapsed() >= beat {
            coordinator.tick()?;
            ticked = Instant::now();
        }
        match requests.recv_timeout(beat.saturating_sub(ticked.elapsed())) {
            Ok((request, reply)) => {
                let answer = match coordinator.handle(&request) {
                    Err(e) if e.is::<Fatal>() || e.is::<rusqlite::Error>() => return Err(e),
                    Err(e) => json!({"error": e.to_string()}),
                    Ok(answer) => answer,
                };
                let _ = reply.send(answer);
            }
            Err(RecvTimeoutError::Timeout) => {}
            Err(e) => return Err(e.into()),
        }
    }
}
