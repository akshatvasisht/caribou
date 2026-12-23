use crate::code;
use crate::wire::{self, DAY_MS, Fatal, Res, Settings};
use rusqlite::{Connection, OptionalExtension, params};
use serde_json::{Value, json};
use std::collections::{HashMap, HashSet};
use std::fs::File;
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::net::{TcpListener, TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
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
    submitter TEXT NOT NULL, project TEXT NOT NULL, command TEXT NOT NULL, source TEXT,
    submitted INTEGER NOT NULL, fails INTEGER NOT NULL DEFAULT 0, outcome TEXT, closed INTEGER,
    machine TEXT, result TEXT, delivered INTEGER NOT NULL DEFAULT 0);
  CREATE TABLE IF NOT EXISTS attempts (job INTEGER NOT NULL, attempt INTEGER NOT NULL,
    machine TEXT NOT NULL, ended INTEGER NOT NULL, how TEXT NOT NULL, exit INTEGER, run_ms INTEGER,
    cpu_ms INTEGER, peak_mb INTEGER, busy_percent INTEGER, PRIMARY KEY (job, attempt)) WITHOUT ROWID;
  CREATE INDEX IF NOT EXISTS jobs_open ON jobs (id) WHERE closed IS NULL;
  CREATE INDEX IF NOT EXISTS jobs_owed ON jobs (result) WHERE result IS NOT NULL AND delivered = 0;
  CREATE INDEX IF NOT EXISTS jobs_closed ON jobs (closed);
  CREATE INDEX IF NOT EXISTS jobs_turns ON jobs (submitter, closed);";

const TAIL_BYTES: u64 = 2000;
const NEWS_BYTES: u64 = 128 * 1024;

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
    source: Option<String>,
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
}

/// What an open job was submitted with that the kernel does not need to know.
struct Open {
    submitter: String,
    machine: Option<String>,
}

fn items(v: &Value) -> impl Iterator<Item = &Value> {
    v.as_array().into_iter().flatten()
}

fn same(a: &Value, b: &Value) -> bool {
    ["nodes", "queue", "alloc", "done"]
        .iter()
        .all(|k| a[k] == b[k])
}

/// Which machines a job may ever use, whatever is happening on them now.
struct Rules {
    open: HashMap<i64, Open>,
    names: HashMap<i64, String>,
}

impl Rules {
    fn could_run(&self, node: &Value, job: &Value) -> bool {
        let name = node["id"].as_i64().and_then(|id| self.names.get(&id));
        let wanted = job["id"].as_i64().and_then(|id| self.open.get(&id));
        let wanted = wanted.and_then(|open| open.machine.as_ref());
        let mut amounts = items(&node["cap"]).zip(items(&job["demand"]).zip(items(&job["each"])));
        (wanted.is_none() || wanted == name)
            && amounts
                .all(|(cap, (demand, each))| cap.as_u64() >= demand.as_u64().max(each.as_u64()))
    }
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
        let store = data.join("code.git");
        code::open_store(&store)?;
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
            store,
            kernel,
            settings: settings.clone(),
            config,
            state,
            scale,
            started: Instant::now(),
            heard: HashMap::new(),
            loads: HashMap::new(),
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
                "INSERT INTO jobs (id, request, submitter, project, command, source, submitted, machine)
                 VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)",
                params![
                    job.id,
                    job.request,
                    job.submitter,
                    job.project,
                    job.command.to_string(),
                    job.source,
                    now as i64,
                    job.machine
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
        let outcome = match event["type"].as_str() {
            Some("complete") if event["out_of_memory"] == true => "out of memory",
            Some("complete") if event["exit"] == 0 => "completed",
            Some("complete") => "failed",
            Some("cancel") => "cancelled",
            Some("fail") => event["why"].as_str().unwrap_or("killed"),
            Some("join") if event["node"]["mode"] == "ownerBusy" => "its machine's owner came back",
            _ => "its machine was lost",
        };
        for id in items(&next["done"]).take(newly_closed) {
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
        for ended in items(&self.state["alloc"]).filter(|a| !still.contains(&key(a))) {
            let (job, attempt) = key(ended);
            let number = |name: &str| event[name].as_i64();
            tx.execute(
                "INSERT INTO attempts SELECT ?1, ?2, name, ?4, ?5, ?6, ?7, ?8, ?9, ?10
                 FROM nodes WHERE id = ?3",
                params![
                    job,
                    attempt,
                    ended["parts"][0]["node"].as_i64(),
                    now as i64,
                    outcome,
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
    fn in_turn(&self, open: &HashMap<i64, Open>) -> Res<Vec<&Value>> {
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
            let submitter = job["id"]
                .as_i64()
                .and_then(|id| Some(&open.get(&id)?.submitter));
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

    fn open_jobs(&self) -> Res<HashMap<i64, Open>> {
        let mut query = self
            .db
            .prepare("SELECT id, submitter, machine FROM jobs WHERE closed IS NULL")?;
        let rows = query.query_map([], |r| {
            let (submitter, machine) = (r.get(1)?, r.get(2)?);
            Ok((r.get(0)?, Open { submitter, machine }))
        })?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    fn names(&self) -> Res<HashMap<i64, String>> {
        let mut query = self.db.prepare("SELECT id, name FROM nodes")?;
        let rows = query.query_map([], |r| Ok((r.get(0)?, r.get(1)?)))?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    fn kind(&self, name: &str) -> Option<usize> {
        items(&self.config["kinds"]).position(|kind| kind == name)
    }

    /// False while something outside the pool leaves too little memory or disk on the machine.
    fn has_room_now(&self, node: &Value, job: &Value) -> Res<bool> {
        let Some(load) = node["id"].as_i64().and_then(|id| self.loads.get(&id)) else {
            return Ok(true);
        };
        let ram = self.kind("ram_mb").and_then(|i| job["demand"][i].as_u64());
        let disk = self.settings.num("disk_reserve_mb")?;
        Ok(load["ram_free_mb"]
            .as_u64()
            .is_none_or(|free| Some(free) >= ram)
            && load["disk_free_mb"]
                .as_u64()
                .is_none_or(|free| free >= disk))
    }

    /// The machine a job waiting too long is promised, or nothing if it fits none that is up.
    fn hold<'a>(&'a self, rules: &Rules) -> Res<Option<(&'a Value, &'a Value)>> {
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
            let mut able = self.up();
            able.retain(|node| rules.could_run(node, job));
            able.sort_by_key(|node| self.wastes_gpu(node, job));
            if let Some(node) = able.first() {
                return Ok(Some((&job["id"], &node["id"])));
            }
        }
        Ok(None)
    }

    fn wastes_gpu(&self, node: &Value, job: &Value) -> bool {
        self.kind("vram_mb")
            .is_some_and(|i| node["cap"][i].as_u64() > Some(0) && job["demand"][i] == 0)
    }

    /// Each job's machines, least busy first. Jobs earlier in the plan count as load for later ones.
    fn plan(&self) -> Res<Vec<Value>> {
        let rules = Rules {
            open: self.open_jobs()?,
            names: self.names()?,
        };
        let hold = self.hold(&rules)?;
        let cores = self.kind("cores").ok_or("kernel config")?;
        let step = self.settings.num("load_step_percent")?.max(1);
        let mut booked: HashMap<Option<i64>, Vec<u64>> = HashMap::new();
        let book = |booked: &mut HashMap<_, Vec<u64>>, node: &Value, demand: &Value| {
            let sum = booked.entry(node.as_i64()).or_default();
            sum.resize(items(demand).count(), 0);
            for (total, more) in sum.iter_mut().zip(items(demand)) {
                *total += more.as_u64().unwrap_or(0);
            }
        };
        for part in items(&self.state["alloc"]).flat_map(|a| items(&a["parts"])) {
            book(&mut booked, &part["node"], &part["demand"]);
        }
        let mut plan = Vec::new();
        for job in self.in_turn(&rules.open)? {
            let mut able = Vec::new();
            for node in self.up() {
                let promised = hold
                    .is_some_and(|(held_for, held)| node["id"] == *held && job["id"] != *held_for);
                if !promised && rules.could_run(node, job) && self.has_room_now(node, job)? {
                    able.push(node);
                }
            }
            able.sort_by_cached_key(|node| {
                let id = node["id"].as_i64();
                let taken = booked.get(&id).map_or(0, |b| b[cores]);
                let taken = taken * 100 / node["cap"][cores].as_u64().unwrap_or(0).max(1);
                let seen = id.and_then(|id| self.loads.get(&id));
                let busy = seen.and_then(|l| l["busy_percent"].as_u64()).unwrap_or(0);
                (self.wastes_gpu(node, job), busy.max(taken) / step)
            });
            let fits = |node: &&&Value| {
                let taken = booked.get(&node["id"].as_i64());
                items(&node["cap"])
                    .zip(items(&job["demand"]))
                    .enumerate()
                    .all(|(i, (cap, more))| {
                        let taken = taken.map_or(0, |b| b[i]);
                        cap.as_u64() >= more.as_u64().map(|more| more + taken)
                    })
            };
            if let Some(node) = able.iter().find(fits) {
                book(&mut booked, &node["id"], &job["demand"]);
            }
            if !able.is_empty() {
                let ids: Vec<&Value> = able.iter().map(|node| &node["id"]).collect();
                plan.push(json!([job["id"], ids]));
            }
        }
        Ok(plan)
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
        let machine = request["on"].as_str();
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
        let demand = self.vector(needs);
        let job = json!({"id": id, "demand": demand, "each": self.vector(&json!({"local": 1}))});
        let row = NewJob {
            id,
            request: key,
            submitter: request["submitter"].as_str().ok_or("submitter missing")?,
            project: request["project"].as_str().ok_or("project missing")?,
            command: &request["command"],
            source: Some(&request["source"])
                .filter(|s| s.is_object())
                .map(Value::to_string),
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
        Ok(json!({"nodes": nodes, "jobs": jobs}))
    }

    fn name(&self, node: &Value) -> Res<String> {
        let name = "SELECT name FROM nodes WHERE id = ?1";
        Ok(self.db.query_row(name, [node.as_i64()], |r| r.get(0))?)
    }

    /// One job, or every open one with the last few that closed.
    fn jobs(&self, only: Option<i64>) -> Res<Vec<Value>> {
        let rules = Rules {
            open: self.open_jobs()?,
            names: self.names()?,
        };
        let hold = self.hold(&rules)?;
        let waiting: HashMap<Option<i64>, &Value> = items(&self.state["queue"])
            .map(|q| (q["id"].as_i64(), q))
            .collect();
        let running: HashMap<Option<i64>, &Value> = items(&self.state["alloc"])
            .map(|a| (a["spec"]["id"].as_i64(), a))
            .collect();
        let mut query = self.db.prepare(
            "SELECT id, request, command, outcome, fails, submitter, project, source, result, delivered,
               attempts.machine, attempts.attempt, attempts.exit, how, run_ms, peak_mb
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
            } else if let Some(spec) = waiting.get(&Some(id)) {
                let mut machines = items(&self.state["nodes"]).peekable();
                let too_big =
                    machines.peek().is_some() && !machines.any(|n| rules.could_run(n, spec));
                job["state"] = match hold {
                    _ if too_big => match rules.open.get(&id).and_then(|o| o.machine.as_ref()) {
                        Some(name) => format!("too big for {name}").into(),
                        None => "too big for any machine".into(),
                    },
                    Some((held_for, node)) if *held_for == id => {
                        format!("next on {}", self.name(node)?).into()
                    }
                    _ => "waiting".into(),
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
        let old = wire::now_ms(1).saturating_sub(self.settings.num("keep_days")? * DAY_MS) / 1000;
        for (name, commit, made) in code::stored(&self.store)? {
            if made >= old {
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

fn serve(stream: TcpStream, store: &Path, queue: Sender<(Value, Sender<Value>)>) -> Res<()> {
    stream.set_read_timeout(Some(Duration::from_secs(5)))?;
    stream.set_write_timeout(Some(Duration::from_secs(5)))?;
    let mut input = BufReader::new(stream.try_clone()?);
    let request = wire::read_message(&mut input)?;
    if request["do"] == "git" {
        return code::serve(store, request["service"].as_str().unwrap_or(""), input);
    }
    let (sender, reply) = mpsc::channel();
    queue.send((request, sender))?;
    wire::write_message(&stream, &reply.recv()?)
}

/// A broken database or clock ends the coordinator. Anything else is only this request's problem.
fn answer(result: Res<Value>) -> Res<Value> {
    match result {
        Err(e) if e.is::<Fatal>() || e.is::<rusqlite::Error>() => Err(e),
        Err(e) => Ok(json!({"error": e.to_string()})),
        Ok(answer) => Ok(answer),
    }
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
    let store = coordinator.store.clone();
    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let (queue, store) = (sender.clone(), store.clone());
            std::thread::spawn(move || {
                let _ = serve(stream, &store, queue);
            });
        }
    });
    let beat = coordinator.beat()?;
    let mut ticked = Instant::now();
    let mut cleaned: Option<Instant> = None;
    let mut held: Vec<Held> = Vec::new();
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
