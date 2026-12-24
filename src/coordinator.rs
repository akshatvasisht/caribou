use crate::access::Access;
use crate::code;
use crate::database;
use crate::folder;
use crate::kernel::{
    Alloc, Event, Facts, Failure, Going, Kernel, Node, Part, Seen, Shut, State, Told, Vector,
    Waiting, Why, Wish,
};
use crate::machine;
use crate::progress::Shelf;
use crate::protocol::{
    Accepted, Amounts, Assigned, Attempt, Cancel, Cancelled, Config, Delivered, Done, Ending,
    Follow, Followed, Forget, Git, Heard, InPool, Job, Join, Joined, Machine, Measured, Mode, News,
    Order, Output, Renew, Request, Save, Saved, Shown, Status, Stored, Submit, Submitted, Usage,
};
use crate::service::{self, still_alive, tell_systemd};
use crate::tool;
use crate::wire::{
    self, Answer, DAY_MS, Fatal, MB, MINUTE_MS, OUTPUT_BYTES, Res, SECOND_MS, Settings, TIMEOUT,
};
use rusqlite::{Connection, OptionalExtension, Transaction, params};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufReader, Read, Seek, SeekFrom, Write};
use std::net::{TcpListener, TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError, Sender};
use std::time::{Duration, Instant};

const TAIL_BYTES: u64 = 2000;
const CLOSED_JOBS_SHOWN: i64 = 20;

struct Held {
    request: Request,
    reply: Sender<Answer>,
    since: Instant,
}

/// Each request held open takes two. No system allows less than this.
const OPEN_FILES: u32 = 4096;

struct Coordinator {
    _alone: File,
    db: Connection,
    data: PathBuf,
    disk_full: Arc<AtomicBool>,
    output: PathBuf,
    store: PathBuf,
    shelf: Shelf,
    kernel: Kernel,
    settings: Settings,
    config: Config,
    state: State,
    scale: u64,
    started: Instant,
    heard: HashMap<i64, Instant>,
    loads: HashMap<i64, Usage>,
    paths: HashMap<i64, BTreeMap<String, bool>>,
    told: Told,
    cannot_place: String,
}

const LOST: (&str, Option<&str>) = ("its machine was lost", Some("lost"));

fn how_it_ended(event: &Event) -> (&str, Option<&str>) {
    match event {
        Event::Complete { report, .. } if report.out_of_memory => ("out of memory", Some("job")),
        Event::Complete { report, .. } if report.exit == Some(0) => ("completed", Some("job")),
        Event::Complete { .. } => ("failed", Some("job")),
        Event::Fill { .. } => ("gave up", None),
        Event::Cancel { .. } => ("cancelled", None),
        Event::Fail { why, lost, .. } => (why, Some(if *lost { "lost" } else { "unknown" })),
        Event::Join { node } if node.mode == Mode::OwnerBusy => {
            ("its machine's owner came back", None)
        }
        _ => LOST,
    }
}

/// Whether an attempt ended because of this event. If not, its lease ran out.
fn ended_by(event: &Event, ended: &Alloc) -> bool {
    match event {
        Event::Join { node } => node.id == ended.node(),
        Event::Cancel { job } | Event::Complete { job, .. } | Event::Fail { job, .. } => {
            *job == ended.spec.id
        }
        _ => false,
    }
}

fn save_job(tx: &Transaction, now: u64, id: i64, job: &Submit, only: Option<i64>) -> Res<()> {
    let source = job.source.as_ref().map(serde_json::to_string).transpose()?;
    tx.execute(
        "INSERT INTO jobs (id, request, submitter, project, command, source, submitted, machine, tree, paths)
         VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)",
        params![
            id,
            job.request,
            job.submitter,
            job.project,
            serde_json::to_string(&job.command)?,
            source,
            now as i64,
            only,
            job.source.as_ref().map(|s| &s.tree),
            serde_json::to_string(&job.needs.paths)?
        ],
    )?;
    Ok(())
}

fn save_attempt(tx: &Transaction, now: u64, ended: &Alloc, event: &Event) -> Res<()> {
    let named = ended_by(event, ended);
    let (outcome, fault) = if named { how_it_ended(event) } else { LOST };
    let (exit, measured) = match event {
        Event::Complete { report, .. } if named => (report.exit, report.measured),
        Event::Fail { measured, .. } if named => (None, *measured),
        _ => (None, Measured::default()),
    };
    let (job, attempt) = ended.attempt();
    tx.execute(
        "INSERT INTO attempts VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11)",
        params![
            job,
            attempt,
            ended.node(),
            now as i64,
            outcome,
            fault,
            exit,
            measured.run_ms.map(|n| n as i64),
            measured.cpu_ms.map(|n| n as i64),
            measured.peak_mb.map(|n| n as i64),
            measured.busy_percent.map(|n| n as i64)
        ],
    )?;
    Ok(())
}

fn amounts(kind: &str, from: &Amounts) -> u64 {
    match kind {
        "cores" => from.cores,
        "ram_mb" => from.ram_mb,
        "vram_mb" => from.vram_mb,
        "local" => from.local,
        _ => 0,
    }
}

impl Coordinator {
    fn open(settings: &Settings) -> Res<Coordinator> {
        let data = settings.data.clone();
        folder::make_private(&data)?;
        let alone = File::create(data.join("coordinator.lock"))?;
        alone
            .try_lock()
            .map_err(|_| "another coordinator is using the data folder")?;
        let scale = settings.time_scale.get();
        let db = database::open(&data, wire::now_ms(scale))?;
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
        let state = saved.map_or(Ok(State::default()), |s| serde_json::from_str(&s))?;
        let shelf = Shelf {
            folder: output.clone(),
            reserve_mb: settings.disk_reserve_mb,
        };
        let running = state.alloc.iter().map(|a| a.spec.id);
        let open: Vec<i64> = state.queue.iter().map(|q| q.id).chain(running).collect();
        shelf.tidy(&open)?;
        let mut kernel = Kernel::new(settings.kernel.clone());
        let config = kernel.config()?;
        let mut c = Coordinator {
            _alone: alone,
            db,
            data,
            disk_full: Arc::new(AtomicBool::new(false)),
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
            paths: HashMap::new(),
            told: Told::default(),
            cannot_place: String::new(),
        };
        c.clock()?;
        c.look_at_disk()?;
        Ok(c)
    }

    fn clock(&self) -> Res<u64> {
        let now = wire::now_ms(self.scale);
        let saved = self.state.clock;
        let allowed = self.settings.largest_clock_error_seconds * SECOND_MS * self.scale;
        if now + allowed < saved {
            return Err(Fatal(
                "the clock is behind the saved state, so leases would not expire. \
                              Fix the clock, then start again",
            )
            .into());
        }
        Ok(now)
    }

    fn event(&mut self, event: &Event, new_job: Option<(&Submit, Option<i64>)>) -> Res<bool> {
        let now = self.clock()?;
        let decision = self.kernel.step(now, &self.state, event)?;
        let next = decision.state;
        let changed = !self.state.same_but_for_the_clock(&next);
        if matches!(event, Event::Fill { .. }) {
            self.told = decision.told.unwrap_or_default();
            if !changed {
                return Ok(false);
            }
        }

        let tx = self.db.transaction()?;
        if let (Event::Submit { job, .. }, Some((submit, only))) = (event, new_job) {
            save_job(&tx, now, *job, submit, only)?;
        }
        tx.execute(
            "INSERT INTO events (now, event) VALUES (?1, ?2)",
            params![now as i64, serde_json::to_string(event)?],
        )?;
        tx.execute(
            "INSERT INTO state VALUES (1, ?1, ?2)
             ON CONFLICT (one) DO UPDATE SET json = excluded.json, last_event = excluded.last_event",
            params![serde_json::to_string(&next)?, tx.last_insert_rowid()],
        )?;
        let (outcome, _) = how_it_ended(event);
        for id in &decision.closed {
            tx.execute(
                "UPDATE jobs SET closed = ?2, outcome = ?3 WHERE id = ?1",
                params![id, now as i64, outcome],
            )?;
        }
        if let (Event::Complete { job, report, .. }, true) = (event, changed) {
            tx.execute(
                "UPDATE jobs SET result = ?2 WHERE id = ?1",
                params![job, report.result],
            )?;
        }
        let still: HashSet<Attempt> = next.alloc.iter().map(Alloc::attempt).collect();
        let before: HashSet<Attempt> = self.state.alloc.iter().map(Alloc::attempt).collect();
        for (job, _) in still.difference(&before) {
            tx.execute(
                "UPDATE jobs SET placed = ?2 WHERE id = ?1",
                params![job, now as i64],
            )?;
        }
        let gone = |a: &&Alloc| !still.contains(&a.attempt());
        for ended in self.state.alloc.iter().filter(gone) {
            save_attempt(&tx, now, ended, event)?;
        }
        tx.commit()?;
        self.state = next;
        decision
            .closed
            .iter()
            .for_each(|job| self.shelf.forget(*job));
        Ok(changed)
    }

    fn beat(&self) -> Duration {
        Duration::from_millis(self.config.heartbeat / self.scale)
    }

    fn look_at_disk(&mut self) -> Res<()> {
        let measured = machine::disk_free_mb(&self.data).inspect_err(|e| {
            println!("disk not measured: {e}");
        });
        let free = measured.unwrap_or(u64::MAX);
        let full = free < self.settings.disk_reserve_mb;
        if full != self.disk_full.swap(full, Ordering::Relaxed) {
            println!("{free} MB of disk is free");
        }
        Ok(())
    }

    fn notes(&self) -> Res<Vec<String>> {
        let mut notes = Vec::new();
        if !self.cannot_place.is_empty() {
            notes.push(format!("jobs cannot be placed: {}", self.cannot_place));
        }
        if self.disk_full.load(Ordering::Relaxed) {
            let disk = "the coordinator's disk is nearly full, so code, output and results wait";
            notes.push(disk.into());
        }
        for entry in std::fs::read_dir(&self.data)? {
            let path = entry?.path();
            let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if name.starts_with(database::BROKEN) {
                notes.push(format!(
                    "the database broke, so caribou went back to its last backup, or to an empty one; \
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

    fn facts(&self) -> Res<Facts> {
        let mut open = self.db.prepare(
            "WITH mine AS (SELECT id, submitter, machine, submitted, placed, paths FROM jobs WHERE closed IS NULL)
             SELECT id, dense_rank() OVER (ORDER BY mine.submitter), coalesce(last, 0), submitted, placed, machine, paths
             FROM mine LEFT JOIN (SELECT submitter, max(closed) AS last FROM jobs
               WHERE submitter IN (SELECT submitter FROM mine) GROUP BY submitter) AS theirs
             ON theirs.submitter = mine.submitter ORDER BY id",
        )?;
        let (mut asks, mut going) = (Vec::new(), Vec::new());
        let mut rows = open.query([])?;
        while let Some(row) = rows.next()? {
            let id: i64 = row.get(0)?;
            let paths: Vec<String> = serde_json::from_str(&row.get::<_, String>(6)?)?;
            let mut runs = self.runs_like(id)?;
            if let Some(alloc) = self.state.alloc.iter().find(|a| a.spec.id == id) {
                going.push(Going {
                    job: id,
                    who: row.get(1)?,
                    placed: row.get(4)?,
                    runs: runs.remove(&alloc.node()).unwrap_or_default(),
                });
            } else {
                asks.push(Waiting {
                    job: id,
                    who: row.get(1)?,
                    since: row.get(2)?,
                    submitted: row.get(3)?,
                    only: self.may_use(row.get(5)?, &paths),
                    failures: self.failures_of(id)?,
                    erred: self.erred(id)?,
                    runs: runs.into_iter().collect(),
                });
            }
        }
        let seen = self.state.nodes.iter().map(|node| {
            let heard = self.heard.get(&node.id).unwrap_or(&self.started);
            let load = self.loads.get(&node.id);
            Seen {
                node: node.id,
                quiet: heard.elapsed().as_millis() as u64 * self.scale,
                busy: load.map_or(0, |l| l.busy_percent),
                ram: load.map(|l| l.ram_for_jobs_mb),
                disk: load.map(|l| l.disk_free_mb),
            }
        });
        let settings = &self.settings;
        Ok(Facts {
            asks,
            going,
            seen: seen.collect(),
            trouble: self.machines_in_trouble()?,
            now: self.clock()?,
            step: settings.equal_load_within_percent.get(),
            silence: settings.avoid_after_missed_heartbeats * self.config.heartbeat,
            least_disk: settings.disk_reserve_mb,
            patience: settings.keep_machine_clear_after_minutes * MINUTE_MS,
            pause: settings.first_retry_after_seconds * SECOND_MS,
            too_many: settings.give_up_after_failures,
            most_lost: settings.give_up_after_lost_machines,
            rest: settings.avoid_bad_machine_minutes * MINUTE_MS,
        })
    }

    /// The machines a job may use, if not all: the one it names, and those that have every path it needs.
    fn may_use(&self, named: Option<i64>, paths: &[String]) -> Option<Vec<i64>> {
        if named.is_none() && paths.is_empty() {
            return None;
        }
        let has =
            |id: &i64, path| self.paths.get(id).and_then(|there| there.get(path)) == Some(&true);
        let nodes = self.state.nodes.iter().map(|node| node.id);
        let able = nodes.filter(|id| {
            named.is_none_or(|named| named == *id) && paths.iter().all(|path| has(id, path))
        });
        Some(able.collect())
    }

    fn failures_of(&self, job: i64) -> Res<Vec<Failure>> {
        let mut query = self.db.prepare(
            "SELECT machine, ended, fault = 'lost' FROM attempts
             WHERE job = ?1 AND fault IN ('unknown', 'lost')",
        )?;
        let rows = query.query_map([job], |r| {
            Ok(Failure {
                node: r.get(0)?,
                time: r.get(1)?,
                lost: r.get(2)?,
            })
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

    /// An error exit counts only if the same code and command finished well on another machine.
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

    /// A run that continued from saved progress has no time.
    fn runs_like(&self, job: i64) -> Res<HashMap<i64, Vec<u64>>> {
        let most = self.settings.learn_from_runs;
        let mut query = self.db.prepare(
            "SELECT machine, how = 'completed', run_ms FROM (SELECT id FROM jobs WHERE (project, command) =
               (SELECT project, command FROM jobs WHERE id = ?1) ORDER BY id DESC LIMIT ?2)
             JOIN attempts ON job = id WHERE fault = 'job' AND (how <> 'completed' OR run_ms IS NOT NULL)
             ORDER BY job DESC",
        )?;
        let limit = most * 2 * self.state.nodes.len() as u64;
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

    /// What the last runs of a command used. If it needs a path, also where they ran: those machines have it, and
    /// booking more than any of them has would leave the job waiting for ever.
    fn used_before(&self, request: &Submit) -> Res<(Amounts, Option<Vec<i64>>)> {
        let mut query = self.db.prepare(
            "SELECT max(peak_mb), CAST(max((cpu_ms + run_ms - 1) / max(run_ms, 1)) AS INTEGER), json_group_array(DISTINCT machine) FROM
               (SELECT id FROM jobs WHERE project = ?1 AND command = ?2 ORDER BY id DESC LIMIT ?3)
             JOIN attempts ON job = id",
        )?;
        let recent = self.settings.learn_from_runs as i64;
        let command = serde_json::to_string(&request.command)?;
        let (peak, cores, ran_on): (Option<i64>, Option<i64>, String) = query
            .query_row(params![request.project, command, recent], |r| {
                Ok((r.get(0)?, r.get(1)?, r.get(2)?))
            })?;
        let spare = 100 + self.settings.spare_memory_percent;
        let used = Amounts {
            ram_mb: (peak.unwrap_or(0) as u64)
                .saturating_mul(spare)
                .div_ceil(100),
            cores: cores.unwrap_or(0) as u64,
            ..Amounts::default()
        };
        let mut ran_on: Vec<i64> = serde_json::from_str(&ran_on)?;
        ran_on.retain(|id| self.in_pool(*id) && !request.needs.paths.is_empty());
        Ok((used, Some(ran_on).filter(|ids| !ids.is_empty())))
    }

    /// Every path that an open job needs.
    fn look_for(&self) -> Res<Vec<String>> {
        let mut query = self.db.prepare(
            "SELECT DISTINCT value FROM jobs, json_each(paths) WHERE closed IS NULL ORDER BY value",
        )?;
        let rows = query.query_map([], |r| r.get(0))?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    fn note_paths(&mut self, request: &Request) -> Res<()> {
        let Request::News(News { worker, paths, .. }) = request else {
            return Ok(());
        };
        if let Some(node) = self.node(worker)?
            && self.paths.insert(node, paths.clone()).as_ref() != Some(paths)
        {
            self.settle()?;
        }
        Ok(())
    }

    fn vector(&self, from: &Amounts) -> Vector {
        let kinds = self.config.kinds.iter();
        kinds.map(|kind| amounts(kind, from)).collect()
    }

    fn amounts(&self, from: &Vector) -> Amounts {
        let of = |name: &str| {
            let place = self.config.kinds.iter().position(|kind| kind == name);
            place.and_then(|i| from.get(i)).copied().unwrap_or(0)
        };
        Amounts {
            cores: of("cores"),
            ram_mb: of("ram_mb"),
            vram_mb: of("vram_mb"),
            local: of("local"),
        }
    }

    fn node(&self, name: &str) -> Res<Option<i64>> {
        let id = "SELECT id FROM nodes WHERE name = ?1";
        Ok(self.db.query_row(id, [name], |r| r.get(0)).optional()?)
    }

    fn in_pool(&self, node: i64) -> bool {
        self.state.nodes.iter().any(|n| n.id == node)
    }

    fn on(&self, node: i64) -> impl Iterator<Item = (&Alloc, &Part)> {
        self.state.alloc.iter().filter_map(move |alloc| {
            let part = alloc.parts.iter().find(|p| p.node == node)?;
            Some((alloc, part))
        })
    }

    fn has_now(&self, node: i64, attempt: Attempt) -> bool {
        self.on(node).any(|(alloc, _)| alloc.attempt() == attempt)
    }

    fn has(&self, node: i64, attempt: Attempt) -> Res<bool> {
        let before = "SELECT EXISTS (SELECT 1 FROM attempts
            WHERE job = ?1 AND attempt = ?2 AND machine = ?3)";
        let ended = params![attempt.0, attempt.1, node];
        Ok(self.has_now(node, attempt) || self.db.query_row(before, ended, |r| r.get(0))?)
    }

    /// A join delayed by the network must not take back jobs the worker has started since.
    fn is_next_join(&self, node: i64, joins: i64) -> Res<bool> {
        let counted = self.db.execute(
            "UPDATE nodes SET joins = joins + 1 WHERE id = ?1 AND joins = ?2",
            params![node, joins],
        )?;
        Ok(counted == 1)
    }

    /// The worker's machine, if it is in the pool.
    fn heard_from(&mut self, worker: &str) -> Res<Option<i64>> {
        let node = self.node(worker)?.filter(|id| self.in_pool(*id));
        if let Some(id) = node {
            self.heard.insert(id, Instant::now());
        }
        Ok(node)
    }

    fn handle(&mut self, request: Request) -> Res<Answer> {
        match request {
            Request::Submit(submit) => Answer::reply::<Submit>(self.submit(&submit)?),
            Request::Cancel(Cancel { job }) => {
                let cancelled = self.event(&Event::Cancel { job }, None)?;
                self.settle()?;
                Answer::reply::<Cancel>(Cancelled { cancelled })
            }
            Request::Join(join) => Answer::reply::<Join>(self.join(&join)?),
            Request::Forget(forget) => Answer::reply::<Forget>(self.forget(&forget.machine)?),
            Request::Renew(renew) => Answer::reply::<Renew>(self.renew(renew)?),
            Request::Complete(ended) => {
                let attempt = (ended.job, ended.attempt);
                let event = Event::Complete {
                    job: ended.job,
                    attempt: ended.attempt,
                    report: ended.report,
                };
                Answer::reply::<Ending>(self.end(&ended.worker, attempt, &event)?)
            }
            Request::Fail(failed) => {
                let attempt = (failed.job, failed.attempt);
                let event = Event::Fail {
                    job: failed.job,
                    attempt: failed.attempt,
                    why: failed.why,
                    lost: failed.lost,
                    measured: failed.measured,
                };
                Answer::reply::<Ending>(self.end(&failed.worker, attempt, &event)?)
            }
            Request::Output(output) => Answer::reply::<Output>(self.output(&output)?),
            Request::Save(save) => {
                let node = self.node(&save.worker)?.unwrap_or(0);
                let saved = self.has_now(node, (save.job, save.attempt));
                if saved {
                    self.shelf.keep(&save)?;
                }
                Answer::reply::<Save>(Saved { saved })
            }
            Request::Status(Status { job }) => Answer::reply::<Status>(self.status(job)?),
            Request::Delivered(Delivered { job }) => {
                self.db
                    .execute("UPDATE jobs SET delivered = 1 WHERE id = ?1", [job])?;
                Answer::reply::<Delivered>(Done {})
            }
            Request::News(_) | Request::Follow(_) | Request::Load(_) | Request::Git(_) => {
                Err("this is answered elsewhere".into())
            }
        }
    }

    fn join(&mut self, join: &Join) -> Res<Joined> {
        let (id, joins): (i64, i64) = self.db.query_row(
            "INSERT INTO nodes (name) VALUES (?1) ON CONFLICT (name) DO UPDATE SET name = name
             RETURNING id, joins",
            [&join.worker],
            |r| Ok((r.get(0)?, r.get(1)?)),
        )?;
        if !self.is_next_join(id, join.joins)? {
            return Ok(Joined::Again { joins });
        }
        let node = Node {
            id,
            cap: self.vector(&join.capacity),
            mode: join.mode,
        };
        self.event(&Event::Join { node }, None)?;
        self.heard.insert(id, Instant::now());
        self.settle()?;
        let config = self.config.clone();
        Ok(Joined::Yes { config })
    }

    fn forget(&mut self, name: &str) -> Res<Done> {
        let Some(node) = self.node(name)?.filter(|id| self.in_pool(*id)) else {
            return Err(format!("no machine {name:?} is in the pool").into());
        };
        self.event(&Event::Leave { node }, None)?;
        if self.in_pool(node) {
            let minutes = self.config.coordinator_lease / MINUTE_MS;
            return Err(format!(
                "{name:?} still has jobs, which may be running there. If it is gone, they are taken \
                 back within {minutes} minutes of its last heartbeat: try again then"
            )
            .into());
        }
        self.settle()?;
        Ok(Done {})
    }

    fn renew(&mut self, renew: Renew) -> Res<InPool<Assigned>> {
        let Some(node) = self.heard_from(&renew.worker)? else {
            return Ok(InPool::No { join: true });
        };
        let running = renew.running;
        self.event(&Event::Renew { node, running }, None)?;
        if let Some(load) = renew.load {
            self.loads.insert(node, load);
        }
        self.settle()?;
        let jobs = self.assigned(node)?;
        Ok(InPool::Yes(Assigned { jobs }))
    }

    fn end(&mut self, worker: &str, attempt: Attempt, event: &Event) -> Res<InPool<Accepted>> {
        let Some(node) = self.heard_from(worker)? else {
            return Ok(InPool::No { join: true });
        };
        if !self.has(node, attempt)? {
            return Ok(InPool::Yes(Accepted { accepted: false }));
        }
        let accepted = self.event(event, None)?;
        self.settle()?;
        Ok(InPool::Yes(Accepted { accepted }))
    }

    fn output(&mut self, output: &Output) -> Res<InPool<Stored>> {
        let Some(node) = self.heard_from(&output.worker)? else {
            return Ok(InPool::No { join: true });
        };
        let ours = self.has(node, (output.job, output.attempt))?;
        let mut later = ours && self.disk_full.load(Ordering::Relaxed);
        if ours
            && !later
            && let Err(e) = self.save_output(output)
        {
            println!("output not saved: {e}");
            later = true;
        }
        Ok(InPool::Yes(Stored { later }))
    }

    fn settle(&mut self) -> Res<()> {
        let facts = self.facts();
        let filled = facts.and_then(|facts| self.event(&Event::Fill { facts }, None));
        let trouble = match filled {
            Err(e) if is_fatal(&*e) => return Err(e),
            Err(e) => e.to_string(),
            Ok(_) => String::new(),
        };
        if trouble != self.cannot_place && !trouble.is_empty() {
            println!("jobs cannot be placed: {trouble}");
        }
        self.cannot_place = trouble;
        Ok(())
    }

    fn submit(&mut self, submit: &Submit) -> Res<Submitted> {
        let known: Option<i64> = self
            .db
            .query_row(
                "SELECT id FROM jobs WHERE request = ?1",
                [&submit.request],
                |r| r.get(0),
            )
            .optional()?;
        if let Some(job) = known {
            return Ok(Submitted { job });
        }
        if submit.command.is_empty() {
            return Err("no command given".into());
        }
        let job: i64 = self
            .db
            .query_row("SELECT coalesce(max(id), 0) + 1 FROM jobs", [], |r| {
                r.get(0)
            })?;
        let mut named = None;
        if let Some(name) = &submit.on {
            named = self.node(name)?;
            if named.is_none() {
                let known = "SELECT coalesce(group_concat(name, ', '), 'none') FROM (SELECT name FROM nodes ORDER BY name)";
                let known: String = self.db.query_row(known, [], |r| r.get(0))?;
                return Err(format!("no machine is called {name:?}; there is {known}").into());
            }
        }
        let needs = &submit.needs;
        let given = self.config.kinds.iter().map(|kind| match kind.as_str() {
            "cores" => needs.cores,
            "ram_mb" => needs.ram_mb,
            "vram_mb" => needs.vram_mb,
            _ => None,
        });
        let least = &self.settings.default_job;
        let (learned, ran_on) = self.used_before(submit)?;
        let wish = Wish {
            given: given.collect(),
            least: self.vector(&Amounts {
                cores: least.cores,
                ram_mb: least.ram_mb,
                vram_mb: least.vram_mb,
                local: 0,
            }),
            learned: self.vector(&learned),
            each: self.vector(&Amounts {
                local: 1,
                ..Amounts::default()
            }),
            only: named.map(|id| vec![id]).or(ran_on),
        };
        self.event(&Event::Submit { job, wish }, Some((submit, named)))?;
        self.settle()?;
        Ok(Submitted { job })
    }

    fn assigned(&self, node: i64) -> Res<Vec<Order>> {
        let mut orders = Vec::new();
        for (alloc, part) in self.on(node) {
            let (job, attempt) = alloc.attempt();
            let (command, project, source): (String, String, Option<String>) = self.db.query_row(
                "SELECT command, project, source FROM jobs WHERE id = ?1",
                [job],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )?;
            orders.push(Order {
                job,
                attempt,
                command: serde_json::from_str(&command)?,
                project,
                source: source.map(|s| serde_json::from_str(&s)).transpose()?,
                booked: self.amounts(&part.demand),
            });
        }
        Ok(orders)
    }

    /// Writes at the position given, so a repeated or late message changes nothing.
    fn save_output(&self, output: &Output) -> Res<()> {
        let mut file = File::options()
            .create(true)
            .write(true)
            .truncate(false)
            .open(self.output_file(output.job, output.attempt))?;
        file.seek(SeekFrom::Start(output.at))?;
        Ok(file.write_all(&wire::text_to_bytes(&output.text))?)
    }

    /// Nothing while there is no news, unless it has waited long enough.
    fn news(&self, request: &Request, waited: bool) -> Res<Option<Answer>> {
        match request {
            Request::News(news) => {
                let node = self.node(&news.worker)?.unwrap_or(0);
                let seen: Vec<Attempt> = self.on(node).map(|(alloc, _)| alloc.attempt()).collect();
                let look_for = self.look_for()?;
                if !waited && news.seen.as_ref() == Some(&seen) && news.paths.keys().eq(&look_for) {
                    return Ok(None);
                }
                Answer::reply::<News>(Heard { seen, look_for }).map(Some)
            }
            Request::Follow(follow) => {
                let followed = self.followed(follow)?;
                if !waited && followed.is_none() {
                    return Ok(None);
                }
                Answer::reply::<Follow>(followed).map(Some)
            }
            _ => Err("this has no news".into()),
        }
    }

    fn followed(&self, seen: &Follow) -> Res<Option<Followed>> {
        let job = self.jobs(Some(seen.job))?.pop().ok_or("no such job")?;
        if seen.key.as_ref().is_some_and(|key| *key != job.key) {
            return Err("this job is gone: the coordinator lost its database".into());
        }
        let same_attempt = job.attempt == seen.attempt;
        let at = if same_attempt { seen.at } else { 0 };
        let text = match job.attempt {
            Some(attempt) => self.read_output(job.job, attempt, at, OUTPUT_BYTES)?,
            None => Vec::new(),
        };
        let same_state = seen.state.as_ref() == Some(&job.state);
        if !job.closed && same_attempt && same_state && text.is_empty() {
            return Ok(None);
        }
        Ok(Some(Followed {
            job,
            at: at + text.len() as u64,
            text: wire::bytes_to_text(&text),
        }))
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

    fn status(&self, only: Option<i64>) -> Res<Shown> {
        let mut nodes = Vec::new();
        for node in &self.state.nodes {
            let id = node.id;
            let mode = match node.mode {
                Mode::OwnerBusy => "ownerBusy",
                Mode::Up if self.told.silent.contains(&id) => "suspect",
                Mode::Up => "up",
            };
            nodes.push(Machine {
                name: self.name(id)?,
                mode: mode.into(),
                lends: self.amounts(&node.cap),
                resting: self.told.resting.contains(&id),
                load: self.loads.get(&id).cloned(),
                heard_seconds_ago: self.heard.get(&id).map(|t| t.elapsed().as_secs()),
            });
        }
        let mut jobs = self.jobs(only)?;
        if let (Some(id), [job]) = (only, jobs.as_mut_slice())
            && let Some(attempt) = job.attempt
        {
            let path = self.output_file(id, attempt);
            if let Ok(found) = path.metadata() {
                let at = found.len().saturating_sub(TAIL_BYTES);
                let tail = self.read_output(id, attempt, at, TAIL_BYTES)?;
                job.output = Some(path);
                job.tail = Some(String::from_utf8_lossy(&tail).into());
            }
        }
        Ok(Shown {
            nodes,
            jobs,
            notes: self.notes()?,
            full: self.disk_full.load(Ordering::Relaxed),
        })
    }

    fn name(&self, node: i64) -> Res<String> {
        let name = "SELECT name FROM nodes WHERE id = ?1";
        Ok(self.db.query_row(name, [node], |r| r.get(0))?)
    }

    fn why_it_waits(&self, job: i64, named: Option<i64>, paths: &[String]) -> Res<String> {
        let mut waiting = self.told.waiting.iter();
        let why = waiting.find(|(id, _)| *id == job).map(|(_, why)| why);
        Ok(match why {
            Some(Why::TooBig) => {
                let mut machine = named.map_or(Ok("any machine".into()), |id| self.name(id))?;
                if !paths.is_empty() {
                    machine += &format!(" that has {}", paths.join(" and "));
                }
                match self.may_use(named, paths) {
                    Some(able) if able.is_empty() => {
                        format!("waiting for {machine}, which is not in the pool")
                    }
                    _ => format!("waiting, too big for {machine}"),
                }
            }
            Some(Why::Pausing) => "waiting to try again".into(),
            Some(Why::Next(node)) => format!("next on {}", self.name(*node)?),
            Some(Why::Behind(node)) => {
                let name = self.name(*node)?;
                format!("waiting for {name}, which should finish it sooner")
            }
            Some(Why::Shut(nodes)) => {
                let said = nodes.iter().map(|(node, shut)| {
                    let name = self.name(*node)?;
                    Ok(match shut {
                        Shut::Owner => format!("the owner of {name} is there or stopped it"),
                        Shut::Silent => format!("{name} does not answer"),
                        Shut::Memory => format!("other programs use the memory of {name}"),
                        Shut::Disk => format!("the disk of {name} is nearly full"),
                    })
                });
                format!("waiting: {}", said.collect::<Res<Vec<_>>>()?.join(", "))
            }
            Some(Why::Room) | None => "waiting".into(),
        })
    }

    fn jobs(&self, only: Option<i64>) -> Res<Vec<Job>> {
        let mut query = self.db.prepare(
            "SELECT id, request, command, outcome,
               (SELECT count(*) FROM attempts WHERE job = id AND fault = 'unknown'), submitter, project, source, result, delivered,
               (SELECT name FROM nodes WHERE nodes.id = attempts.machine), attempts.attempt, attempts.exit,
               how, run_ms, peak_mb, jobs.machine, paths, placed
             FROM jobs LEFT JOIN attempts ON job = id AND attempt =
               (SELECT max(attempt) FROM attempts WHERE job = id)
             WHERE ?1 = id OR (?1 IS NULL AND (closed IS NULL OR id IN
               (SELECT id FROM jobs WHERE closed IS NOT NULL ORDER BY closed DESC LIMIT ?2)))
             ORDER BY id",
        )?;
        let mut rows = query.query([only, Some(CLOSED_JOBS_SHOWN)])?;
        let mut jobs = Vec::new();
        while let Some(row) = rows.next()? {
            let id: i64 = row.get(0)?;
            let (command, source): (String, Option<String>) = (row.get(2)?, row.get(7)?);
            let outcome: Option<String> = row.get(3)?;
            let mut job = Job {
                job: id,
                key: row.get(1)?,
                command: serde_json::from_str(&command)?,
                closed: outcome.is_some(),
                state: outcome.unwrap_or_default(),
                fails: row.get(4)?,
                submitter: row.get(5)?,
                project: row.get(6)?,
                source: source.map(|s| serde_json::from_str(&s)).transpose()?,
                result: row.get(8)?,
                delivered: row.get(9)?,
                machine: row.get(10)?,
                attempt: row.get(11)?,
                exit: row.get(12)?,
                last_attempt: row.get(13)?,
                run_ms: row.get(14)?,
                peak_mb: row.get(15)?,
                placed_seconds_ago: None,
                output: None,
                tail: None,
            };
            if let Some(alloc) = self.state.alloc.iter().find(|a| a.spec.id == id) {
                job.state = format!("placed on {}", self.name(alloc.node())?);
                job.attempt = Some(alloc.spec.attempts);
                let placed: i64 = row.get(18)?;
                let now = wire::now_ms(self.scale) as i64;
                job.placed_seconds_ago = Some((now - placed) / SECOND_MS as i64);
            } else if !job.closed {
                let paths: Vec<String> = serde_json::from_str(&row.get::<_, String>(17)?)?;
                job.state = self.why_it_waits(id, row.get(16)?, &paths)?;
            }
            jobs.push(job);
        }
        Ok(jobs)
    }

    fn forget_old_history(&self) -> Res<()> {
        let cutoff =
            wire::now_ms(self.scale).saturating_sub(self.settings.keep_results_days * DAY_MS);
        self.db.execute(
            "DELETE FROM events WHERE now < ?1 AND json_extract(event, '$.type') IN ('renew', 'fill')",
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
        let old = wire::now_ms(1).saturating_sub(self.settings.keep_results_days * DAY_MS) / 1000;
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
    queue: Sender<(Request, Sender<Answer>)>,
) -> Res<()> {
    stream.set_read_timeout(Some(TIMEOUT))?;
    stream.set_write_timeout(Some(TIMEOUT))?;
    let caller = access
        .look_up(stream.peer_addr()?, stream.local_addr()?)
        .inspect_err(|e| {
            println!("a caller got no answer: {e}");
        })?;
    if let Some(why) = access.refusal(&caller, None) {
        return Answer::refusal(&why).send(&stream);
    }
    let mut input = BufReader::new(stream.try_clone()?);
    let mut request = match wire::read_request(&mut input) {
        Ok(request) => request,
        Err(e) => return Answer::refusal(&format!("not understood: {e}")).send(&stream),
    };
    if let Some(why) = access.refusal(&caller, request.worker()) {
        return Answer::refusal(&why).send(&stream);
    }
    let mut part = None;
    match &mut request {
        Request::Git(Git { service }) => {
            if service == "receive-pack" && full.load(Ordering::Relaxed) {
                return Err("the disk is nearly full".into());
            }
            let free = machine::disk_free_mb(store).unwrap_or(u64::MAX / MB);
            let room = free.saturating_sub(shelf.reserve_mb) * MB;
            return code::serve(store, service, room, input);
        }
        Request::Load(load) => return shelf.send(load, &stream),
        Request::Save(save) => {
            shelf.receive(save, &mut input)?;
            part = Some(save.received.clone());
        }
        _ => {}
    }
    let (sender, reply) = mpsc::channel();
    queue.send((request, sender))?;
    let reply = reply.recv()?;
    if let Some(part) = part {
        let _ = std::fs::remove_file(part);
    }
    reply.send(&stream)
}

fn is_fatal(e: &(dyn std::error::Error + Send + Sync + 'static)) -> bool {
    let database = e.downcast_ref::<rusqlite::Error>();
    e.is::<Fatal>() || database.is_some_and(|e| e.sqlite_error_code().is_some())
}

/// A broken database or clock ends the coordinator. Anything else is only this request's problem.
fn answer(result: Res<Answer>) -> Res<Answer> {
    match result {
        Err(e) if is_fatal(&*e) => Err(e),
        Err(e) => Ok(Answer::refusal(&e.to_string())),
        Ok(answer) => Ok(answer),
    }
}

fn survive(what: &str, done: Res<()>) -> Res<()> {
    match done {
        Err(e) if !is_fatal(&*e) => {
            println!("{what}: {e}");
            Ok(())
        }
        done => done,
    }
}

/// A clock that is ahead ends leases early, and then a job could run twice. The kernel forgets that it
/// was set after hours without internet.
fn clock_was_set() -> bool {
    let args = ["show", "--property=NTPSynchronized", "--value"];
    let said = tool::ask("timedatectl", &args, tool::QUICK);
    matches!(said, Ok(Some(said)) if said.starts_with("yes"))
        || Path::new("/run/systemd/timesync/synchronized").exists()
}

pub fn start(settings: &Settings) -> Res<()> {
    let port = settings.listen.rsplit(':').next().unwrap_or("");
    let unit = format!("cariboucoordinator-{port}.service");
    let files = format!("--property=LimitNOFILE={OPEN_FILES}");
    service::start(settings, &unit, &["coordinator", "here"], &[&files])
}

pub fn run(settings: &Settings) -> Res<()> {
    let mut told = false;
    while !clock_was_set() {
        wire::say_once(
            &mut told,
            "waiting for the clock to be set from the network",
        );
        std::thread::sleep(settings.pause());
    }
    let listen = &settings.listen;
    let address = listen
        .to_socket_addrs()?
        .next()
        .ok_or("bad listen address")?;
    let access = Access::on(address.ip())?;
    let listener = TcpListener::bind(address)?;
    let mut coordinator = Coordinator::open(settings)?;
    let (sender, requests) = mpsc::channel();
    let (store, full) = (coordinator.store.clone(), coordinator.disk_full.clone());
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
    let beat = coordinator.beat();
    let mut ticked = Instant::now();
    let mut cleaned: Option<Instant> = None;
    let mut held: Vec<Held> = Vec::new();
    println!("coordinator ready on {}", settings.listen);
    tell_systemd("READY=1")?;
    loop {
        still_alive()?;
        if cleaned.is_none_or(|t| t.elapsed() > Duration::from_millis(DAY_MS)) {
            survive("old history not deleted", coordinator.forget_old_history())?;
            if !coordinator.disk_full.load(Ordering::Relaxed) {
                let data = coordinator.data.clone();
                std::thread::spawn(move || {
                    if let Err(e) = database::back_up(&data) {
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
            let news = coordinator.news(&one.request, left.is_zero()).transpose();
            let news = news.map(answer).transpose()?;
            if let Some(news) = news {
                let _ = one.reply.send(news);
            } else {
                wait = wait.min(left);
                held.push(one);
            }
        }
        match requests.recv_timeout(wait) {
            Ok((request @ (Request::News(_) | Request::Follow(_)), reply)) => {
                survive("paths not noted", coordinator.note_paths(&request))?;
                held.push(Held {
                    request,
                    reply,
                    since: Instant::now(),
                });
            }
            Ok((request, reply)) => {
                let _ = reply.send(answer(coordinator.handle(request))?);
            }
            Err(RecvTimeoutError::Timeout) => {}
            Err(e) => return Err(e.into()),
        }
    }
}
