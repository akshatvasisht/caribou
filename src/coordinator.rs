use crate::access::Access;
use crate::code;
use crate::database;
use crate::folder;
use crate::kernel::{
    Alloc, Event, Facts, Failure, Going, Kernel, Node, Seen, Shut, State, Told, Waiting, Why, Wish,
};
use crate::machine;
use crate::progress::Shelf;
use crate::protocol::{
    Amounts, Assigned, Attempt, Cancel, Cancelled, Config, Delivered, Done, Drain, Ended, Follow,
    Followed, Forget, Git, Heard, InPool, Job, Join, Joined, Machine, Measured, Mode, News, Order,
    Outcome, Output, PastAttempt, Renew, Report, Request, Save, Shown, Status, Stored, Submit,
    Submitted, Usage, fill_in,
};
use crate::service::{self, still_alive};
use crate::tool;
use crate::wire::{
    self, Answer, DAY_MS, Fatal, MB, MINUTE_MS, OUTPUT_BYTES, Res, SECOND_MS, Settings, TIMEOUT,
};
use rusqlite::{Connection, OptionalExtension, Transaction, params};
use std::collections::hash_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs::File;
use std::io::{BufReader, ErrorKind, Read, Seek, SeekFrom, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::sync::mpsc::{self, RecvTimeoutError, Sender};
use std::time::{Duration, Instant};

const TAIL_BYTES: u64 = 2000;
const CLOSED_JOBS_SHOWN: i64 = 20;
const NO_SUCH_JOB: &str = "no such job";
/// The number of an event is the length of all logged up to it, so that one range of numbers bounds the log's size,
/// however large its events are.
const EVENT_LOG_BYTES: i64 = 16 << 20;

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
    disk_full: bool,
    output: PathBuf,
    store: PathBuf,
    shelf: Shelf,
    kernel: Kernel,
    settings: Settings,
    config: Config,
    state: State,
    scale: u64,
    heard: HashMap<i64, Instant>,
    loads: HashMap<i64, Usage>,
    paths: HashMap<i64, BTreeMap<String, bool>>,
    told: Told,
    cannot_place: String,
    unsettled: bool,
}

const LOST: (&str, Option<&str>) = ("its machine was lost", Some("lost"));

fn how_it_ended(event: &Event) -> (&str, Option<&str>) {
    match event {
        Event::End(Ended { outcome, .. }) => match outcome {
            Outcome::Complete(Report { exit, .. }) => match exit {
                None => ("out of memory", Some("job")),
                Some(0) => ("completed", Some("job")),
                Some(_) => ("failed", Some("job")),
            },
            Outcome::Fail { why, lost, .. } => (why, Some(if *lost { "lost" } else { "unknown" })),
        },
        Event::Fill { .. } => ("gave up", None),
        Event::Cancel { .. } => ("cancelled", None),
        Event::Join { node } if node.mode == Mode::OwnerBusy => {
            ("its machine's owner came back or stopped it", None)
        }
        _ => LOST,
    }
}

fn command_of(saved: &str, part: Option<u32>) -> Res<Vec<String>> {
    let words: Vec<String> = serde_json::from_str(saved)?;
    Ok(words.iter().map(|word| fill_in(word, part)).collect())
}

fn save_job(tx: &Transaction, now: u64, id: i64, job: &Submit, only: Option<i64>) -> Res<()> {
    let source = job.source.as_ref().map(serde_json::to_string).transpose()?;
    tx.execute(
        "INSERT INTO jobs (id, request, submitter, project, command, source, submitted, machine, tree, paths, part)
         VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11)",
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
            serde_json::to_string(&job.needs.paths)?,
            job.part
        ],
    )?;
    Ok(())
}

fn save_attempt(tx: &Transaction, now: u64, ended: &Alloc, event: Option<&Event>) -> Res<()> {
    let (outcome, fault) = event.map_or(LOST, how_it_ended);
    let (exit, measured) = match event {
        Some(Event::End(ended)) => match &ended.outcome {
            Outcome::Complete(report) => (report.exit, report.measured),
            Outcome::Fail { measured, .. } => (None, *measured),
        },
        _ => (None, Measured::default()),
    };
    let (job, attempt) = ended.attempt();
    tx.execute(
        "INSERT INTO attempts VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)",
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
            measured.peak_mb.map(|n| n as i64)
        ],
    )?;
    Ok(())
}

impl Coordinator {
    fn open(settings: &Settings) -> Res<Coordinator> {
        let data = settings.data.clone();
        folder::make_private(&data)?;
        let alone = File::create(data.join("coordinator.lock"))?;
        alone
            .try_lock()
            .map_err(|_| "another coordinator is using the data folder")?;
        let mut kernel = Kernel::new(settings.kernel.clone());
        let config = kernel.config()?;
        let scale = settings.time_scale.get();
        let db = database::open(&data, wire::now_ms(scale))?;
        let saved: Option<String> = db
            .query_row("SELECT json FROM state", [], |r| r.get(0))
            .optional()?;
        let output = data.join("job-output");
        std::fs::create_dir_all(&output)?;
        let store = data.join("code.git");
        code::open_store(&store)?;
        let state = saved.map_or(Ok(State::default()), |s| serde_json::from_str(&s));
        let state = state.map_err(|e| {
            format!("the saved state in {} is from another version of caribou: install the newest, or move that folder away: {e}", data.display())
        })?;
        let shelf = Shelf {
            folder: output.clone(),
            reserve_mb: settings.disk_reserve_mb,
        };
        let running = state.alloc.iter().map(|a| a.spec.id);
        let open: Vec<i64> = state.queue.iter().map(|q| q.id).chain(running).collect();
        shelf.tidy(&open)?;
        let mut c = Coordinator {
            _alone: alone,
            db,
            data,
            disk_full: false,
            output,
            store,
            shelf,
            kernel,
            settings: settings.clone(),
            config,
            state,
            scale,
            heard: HashMap::new(),
            loads: HashMap::new(),
            paths: HashMap::new(),
            told: Told::default(),
            cannot_place: String::new(),
            unsettled: false,
        };
        c.clock()?;
        c.look_at_disk();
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
        self.unsettled = !matches!(event, Event::Fill { .. });
        let now = self.clock()?;
        let decision = self.kernel.step(now, &self.state, event)?;
        let next = decision.state;
        let changed = !self.state.same_but_for_the_clock(&next);
        if matches!(event, Event::Fill { .. }) {
            self.told = decision.told.unwrap_or_default();
            if !changed && next.clock < self.state.clock + self.config.heartbeat {
                return Ok(false);
            }
        }

        let tx = self.db.transaction()?;
        if let (Event::Submit { job, .. }, Some((submit, only))) = (event, new_job) {
            save_job(&tx, now, *job, submit, only)?;
        }
        tx.execute(
            "INSERT INTO events
             VALUES (coalesce((SELECT max(id) FROM events), 0) + length(?2), ?1, ?2)",
            params![now as i64, serde_json::to_string(event)?],
        )?;
        let logged = tx.last_insert_rowid();
        tx.execute(
            "DELETE FROM events WHERE id <= ?1",
            [logged - EVENT_LOG_BYTES],
        )?;
        tx.execute(
            "INSERT INTO state VALUES (1, ?1, ?2)
             ON CONFLICT (one) DO UPDATE SET json = excluded.json, last_event = excluded.last_event",
            params![serde_json::to_string(&next)?, logged],
        )?;
        let (outcome, _) = how_it_ended(event);
        let result = match event {
            Event::End(Ended {
                outcome: Outcome::Complete(report),
                ..
            }) => report.result.as_ref(),
            _ => None,
        };
        for id in &decision.closed {
            tx.execute(
                "UPDATE jobs SET closed = ?2, outcome = ?3, result = ?4 WHERE id = ?1",
                params![id, now as i64, outcome, result],
            )?;
        }
        let still: HashSet<Attempt> = next.alloc.iter().map(Alloc::attempt).collect();
        let gone = |a: &&Alloc| !still.contains(&a.attempt());
        for ended in self.state.alloc.iter().filter(gone) {
            let event = Some(event).filter(|_| !decision.expired.contains(&ended.spec.id));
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

    fn look_at_disk(&mut self) {
        match machine::disk_free_mb(&self.data) {
            Err(e) => println!("disk not measured: {e}"),
            Ok(free) => {
                let full = free < self.settings.disk_reserve_mb;
                if full != std::mem::replace(&mut self.disk_full, full) {
                    println!("{free} MB of disk is free");
                }
            }
        }
    }

    fn notes(&self) -> Res<Vec<String>> {
        let mut notes = Vec::new();
        if !self.cannot_place.is_empty() {
            notes.push(format!("jobs cannot be placed: {}", self.cannot_place));
        }
        if self.disk_full {
            let disk =
                "the coordinator's disk is nearly full, so code, long output and results wait";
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

    fn facts(&self) -> Res<Facts> {
        let mut open = self.db.prepare_cached(
            "SELECT id, dense_rank() OVER (ORDER BY submitter), submitted, machine, paths, project, command
             FROM jobs WHERE closed IS NULL ORDER BY id",
        )?;
        let (mut asks, mut going) = (Vec::new(), Vec::new());
        let mut known: HashMap<(String, String), HashMap<i64, Vec<u64>>> = HashMap::new();
        let mut rows = open.query([])?;
        while let Some(row) = rows.next()? {
            let id: i64 = row.get(0)?;
            let paths: Vec<String> = serde_json::from_str(&row.get::<_, String>(4)?)?;
            let runs = match known.entry((row.get(5)?, row.get(6)?)) {
                Entry::Occupied(same) => same.into_mut(),
                Entry::Vacant(first) => first.insert(self.runs_like(id)?),
            };
            if let Some(alloc) = self.state.alloc.iter().find(|a| a.spec.id == id) {
                going.push(Going {
                    job: id,
                    who: row.get(1)?,
                    placed: alloc.since,
                    runs: runs.get(&alloc.node()).cloned().unwrap_or_default(),
                });
            } else {
                asks.push(Waiting {
                    job: id,
                    who: row.get(1)?,
                    submitted: row.get(2)?,
                    only: self.may_use(row.get(3)?, &paths),
                    failures: self.failures_of(id)?,
                    erred: self.erred(id)?,
                    runs: runs.iter().map(|(n, t)| (*n, t.clone())).collect(),
                });
            }
        }
        let seen = self.state.nodes.iter().filter_map(|node| {
            let heard = self.heard.get(&node.id)?;
            let load = self.loads.get(&node.id);
            Some(Seen {
                node: node.id,
                quiet: heard.elapsed().as_millis() as u64 * self.scale,
                busy: load.map_or(0, |l| l.busy_percent),
                ram: load.map(|l| l.ram_for_jobs_mb),
                disk: load.map(|l| l.disk_free_mb),
            })
        });
        let settings = &self.settings;
        Ok(Facts {
            asks,
            going,
            seen: seen.collect(),
            drained: self.drained()?,
            trouble: self.machines_in_trouble()?,
            step: settings.equal_load_or_speed_within_percent.get(),
            least_disk: settings.disk_reserve_mb,
            patience: settings.keep_machine_clear_after_minutes * MINUTE_MS,
            pause: settings.first_retry_after_seconds * SECOND_MS,
            too_many: settings.give_up_after_failures.get(),
            most_lost: settings.give_up_after_lost_machines.get(),
            rest: settings.avoid_bad_machine_minutes * MINUTE_MS,
        })
    }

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
        let mut query = self.db.prepare_cached(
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

    fn erred(&self, job: i64) -> Res<Vec<i64>> {
        let mut query = self.db.prepare_cached(
            "SELECT attempts.machine FROM jobs AS this JOIN jobs AS other
               ON other.tree = this.tree AND other.command = this.command AND other.project = this.project
                 AND other.part IS this.part
             JOIN attempts ON job = other.id WHERE this.id = ?1 GROUP BY attempts.machine
             HAVING max(how = 'failed') AND NOT max(how = 'completed')",
        )?;
        let rows = query.query_map([job], |r| r.get(0))?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    /// An error exit counts only if the same code and command finished well on another machine.
    fn machines_in_trouble(&self) -> Res<Vec<(i64, (i64, i64))>> {
        let mut query = self.db.prepare_cached(
            "SELECT nodes.id, count(DISTINCT job), max(ended) FROM nodes JOIN attempts AS bad ON machine = nodes.id
             WHERE ended > (SELECT coalesce(max(ended), 0) FROM attempts
               WHERE machine = nodes.id AND how = 'completed')
             AND (fault = 'unknown' OR (how = 'failed' AND EXISTS (SELECT 1 FROM jobs AS this
               JOIN jobs AS other ON other.tree = this.tree AND other.command = this.command
                 AND other.project = this.project AND other.part IS this.part
               JOIN attempts AS good ON good.job = other.id
               WHERE this.id = bad.job AND good.how = 'completed' AND good.machine <> bad.machine)))
             GROUP BY nodes.id",
        )?;
        let rows = query.query_map([], |r| Ok((r.get(0)?, (r.get(1)?, r.get(2)?))))?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    /// A run that continued from saved progress has no time.
    fn runs_like(&self, job: i64) -> Res<HashMap<i64, Vec<u64>>> {
        let most = self.settings.learn_from_runs;
        let mut query = self.db.prepare_cached(
            "SELECT machine, how = 'completed', run_ms FROM (SELECT id FROM jobs WHERE (project, command) =
               (SELECT project, command FROM jobs WHERE id = ?1) AND closed IS NOT NULL ORDER BY closed DESC LIMIT ?2)
             JOIN attempts ON job = id WHERE fault = 'job' AND (how <> 'completed' OR run_ms IS NOT NULL)
             ORDER BY ended DESC",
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

    /// What a command used lately. No crashed or cancelled run pushes out one that shows what it needs. If it needs a
    /// path, also where it ran: booking more than any of those machines has would leave the job waiting for ever.
    fn used_before(&self, request: &Submit) -> Res<(Amounts, Option<Vec<i64>>)> {
        let mut query = self.db.prepare_cached(
            "SELECT max(peak_mb), CAST(max((cpu_ms + run_ms - 1) / run_ms) AS INTEGER), json_group_array(DISTINCT machine) FROM
               (SELECT id FROM (SELECT id FROM jobs WHERE project = ?1 AND command = ?2 AND closed IS NOT NULL
                  ORDER BY closed DESC LIMIT ?3)
                UNION SELECT id FROM (SELECT id FROM jobs WHERE project = ?1 AND command = ?2
                  AND outcome IN ('completed', 'out of memory') ORDER BY closed DESC LIMIT ?3))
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

    fn look_for(&self) -> Res<Vec<String>> {
        let mut query = self.db.prepare_cached(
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
            self.unsettled = true;
        }
        Ok(())
    }

    fn node(&self, name: &str) -> Res<Option<i64>> {
        let id = "SELECT id FROM nodes WHERE name = ?1";
        Ok(self.db.query_row(id, [name], |r| r.get(0)).optional()?)
    }

    fn known(&self, name: &str) -> Res<i64> {
        if let Some(id) = self.node(name)? {
            return Ok(id);
        }
        let known = "SELECT coalesce(group_concat(name, ', '), 'none') FROM (SELECT name FROM nodes ORDER BY name)";
        let known: String = self.db.query_row(known, [], |r| r.get(0))?;
        Err(format!("no machine is called {name:?}; there is {known}").into())
    }

    fn drained(&self) -> Res<Vec<i64>> {
        let mut query = self
            .db
            .prepare_cached("SELECT id FROM nodes WHERE drained")?;
        let rows = query.query_map([], |r| r.get(0))?;
        Ok(rows.collect::<Result<_, _>>()?)
    }

    fn in_pool(&self, node: i64) -> bool {
        self.state.nodes.iter().any(|n| n.id == node)
    }

    fn on(&self, node: Option<i64>) -> impl Iterator<Item = &Alloc> {
        let placed = self.state.alloc.iter();
        placed.filter(move |alloc| Some(alloc.node()) == node)
    }

    fn has_now(&self, node: Option<i64>, attempt: Attempt) -> bool {
        self.on(node).any(|alloc| alloc.attempt() == attempt)
    }

    fn has(&self, node: i64, attempt: Attempt) -> Res<bool> {
        let before = "SELECT EXISTS (SELECT 1 FROM attempts
            WHERE job = ?1 AND attempt = ?2 AND machine = ?3)";
        let ended = params![attempt.0, attempt.1, node];
        Ok(self.has_now(Some(node), attempt) || self.db.query_row(before, ended, |r| r.get(0))?)
    }

    /// A join delayed by the network must not take back jobs the worker has started since.
    fn is_next_join(&self, node: i64, joins: i64) -> Res<bool> {
        let counted = self.db.execute(
            "UPDATE nodes SET joins = joins + 1 WHERE id = ?1 AND joins = ?2",
            params![node, joins],
        )?;
        Ok(counted == 1)
    }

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
                if !cancelled && self.jobs(Some(job), None)?.is_empty() {
                    return Err(NO_SUCH_JOB.into());
                }
                Answer::reply::<Cancel>(Cancelled { cancelled })
            }
            Request::Join(join) => Answer::reply::<Join>(self.join(&join)?),
            Request::Forget(forget) => Answer::reply::<Forget>(self.forget(&forget.machine)?),
            Request::Drain(drain) => Answer::reply::<Drain>(self.drain(&drain)?),
            Request::Renew(renew) => Answer::reply::<Renew>(self.renew(renew)?),
            Request::Ended(ended) => Answer::reply::<Ended>(self.end(ended)?),
            Request::Output(output) => Answer::reply::<Output>(self.output(&output)?),
            Request::Save(save) => {
                let node = self.node(&save.worker)?;
                if !self.has_now(node, (save.job, save.attempt)) {
                    return Err("this attempt was given up".into());
                }
                self.shelf.keep(&save)?;
                Answer::reply::<Save>(Done {})
            }
            Request::Status(status) => Answer::reply::<Status>(self.status(&status)?),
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
            cap: join.capacity.clone(),
            mode: join.mode,
            speed: join.speed,
        };
        self.event(&Event::Join { node }, None)?;
        self.heard.insert(id, Instant::now());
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
        Ok(Done {})
    }

    /// It lasts through every restart, since only the owner knows when the machine is ready again.
    fn drain(&mut self, drain: &Drain) -> Res<Done> {
        let node = self.known(&drain.machine)?;
        let change = "UPDATE nodes SET drained = ?2 WHERE id = ?1";
        self.db.execute(change, params![node, drain.on])?;
        self.unsettled = true;
        Ok(Done {})
    }

    fn renew(&mut self, renew: Renew) -> Res<InPool<Assigned>> {
        let Some(node) = self.heard_from(&renew.worker)? else {
            return Ok(None);
        };
        let running = renew.running;
        self.event(&Event::Renew { node, running }, None)?;
        if let Some(load) = renew.load {
            self.loads.insert(node, load);
        }
        let jobs = self.assigned(node)?;
        Ok(Some(Assigned { jobs }))
    }

    /// The worker deletes its copy of the output once this is answered.
    fn end(&mut self, ended: Ended) -> Res<InPool<Done>> {
        let Some(node) = self.heard_from(&ended.worker)? else {
            return Ok(None);
        };
        if self.has(node, (ended.job, ended.attempt))? {
            match File::open(self.output_file(ended.job, ended.attempt)) {
                Err(e) if e.kind() == ErrorKind::NotFound => {}
                output => output?.sync_all()?,
            }
            self.event(&Event::End(ended), None)?;
        }
        Ok(Some(Done {}))
    }

    /// A nearly full disk still takes the start of each output, which is small, or no job that ends could be reported.
    fn output(&mut self, output: &Output) -> Res<InPool<Stored>> {
        let Some(node) = self.heard_from(&output.worker)? else {
            return Ok(None);
        };
        let ours = self.has(node, (output.job, output.attempt))?;
        let mut later = ours && self.disk_full && output.at >= OUTPUT_BYTES;
        if ours
            && !later
            && let Err(e) = self.save_output(output)
        {
            println!("output not saved: {e}");
            later = true;
        }
        Ok(Some(Stored { later }))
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
        let number = "SELECT max(coalesce(max(id), 0) + 1, ?1) FROM jobs";
        let job: i64 = self
            .db
            .query_row(number, [wire::now_ms(1) as i64], |r| r.get(0))?;
        let named = submit.on.as_ref().map(|name| self.known(name));
        let named = named.transpose()?;
        let least = &self.settings.default_job;
        let (learned, ran_on) = self.used_before(submit)?;
        let wish = Wish {
            given: submit.needs.clone(),
            least: Amounts {
                cores: least.cores.get(),
                ram_mb: least.ram_mb.get(),
                vram_mb: least.vram_mb,
                local: 0,
            },
            learned,
            each: Amounts {
                local: 1,
                ..Amounts::default()
            },
            only: named.map(|id| vec![id]).or(ran_on),
        };
        self.event(&Event::Submit { job, wish, named }, Some((submit, named)))?;
        Ok(Submitted { job })
    }

    fn assigned(&self, node: i64) -> Res<Vec<Order>> {
        let mut orders = Vec::new();
        let taken = self.state.clock + self.config.coordinator_lease - self.config.worker_lease;
        for alloc in self.on(Some(node)) {
            let (job, attempt) = alloc.attempt();
            let (command, part, project, source): (String, _, String, Option<String>) =
                self.db.query_row(
                    "SELECT command, part, project, source FROM jobs WHERE id = ?1",
                    [job],
                    |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)),
                )?;
            orders.push(Order {
                job,
                attempt,
                lease: alloc.parts[0].deadline.saturating_sub(taken),
                command: command_of(&command, part)?,
                project,
                source: source.map(|s| serde_json::from_str(&s)).transpose()?,
                booked: alloc.parts[0].demand.clone(),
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

    fn news(&self, request: &Request, waited: bool) -> Res<Option<Answer>> {
        match request {
            Request::News(news) => {
                let node = self.node(&news.worker)?;
                let seen: Vec<Attempt> = self.on(node).map(Alloc::attempt).collect();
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
        let job = self.jobs(Some(seen.job), None)?.pop().ok_or(NO_SUCH_JOB)?;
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

    fn status(&self, asked: &Status) -> Res<Shown> {
        let mut nodes = Vec::new();
        let drained = self.drained()?;
        for node in &self.state.nodes {
            let id = node.id;
            let mode = match node.mode {
                _ if drained.contains(&id) && self.on(Some(id)).next().is_some() => "draining",
                _ if drained.contains(&id) => "drained",
                Mode::OwnerBusy => "ownerBusy",
                Mode::Up if self.told.silent.contains(&id) => "suspect",
                Mode::Up => "up",
            };
            nodes.push(Machine {
                name: self.name(id)?,
                mode: mode.into(),
                lends: node.cap.clone(),
                resting: self.told.resting.contains(&id),
                load: self.loads.get(&id).cloned(),
                heard_seconds_ago: self.heard.get(&id).map(|t| t.elapsed().as_secs()),
            });
        }
        let mut jobs = self.jobs(asked.job, asked.project.as_ref())?;
        if let (Some(id), [job]) = (asked.job, jobs.as_mut_slice())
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
        let mut notes = self.notes()?;
        if let Some(project) = &asked.project {
            let others = "SELECT count(*) FROM jobs WHERE closed IS NULL AND project <> ?1";
            let others: i64 = self.db.query_row(others, [project], |r| r.get(0))?;
            notes.push(format!(
                "open jobs of other projects: {others}; to list them: cd / && caribou status"
            ));
        }
        Ok(Shown {
            nodes,
            jobs,
            notes,
            full: self.disk_full,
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
                    machine += &format!(" that has {} (not empty)", paths.join(" and "));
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
                        Shut::Drained => format!("{name} is drained"),
                        Shut::Owner => format!("the owner of {name} is there or stopped it"),
                        Shut::Silent => format!("{name} does not answer"),
                        Shut::Memory => format!("other programs use the memory of {name}"),
                        Shut::Disk => format!("the disk of {name} is nearly full"),
                    })
                });
                format!("waiting: {}", said.collect::<Res<Vec<_>>>()?.join(", "))
            }
            Some(Why::Room) if self.state.nodes.is_empty() => {
                "waiting: no machine has joined yet: run caribou worker on each".into()
            }
            Some(Why::Room) => match named {
                Some(id) => format!("waiting for room on {}", self.name(id)?),
                None => "waiting for a machine with room".into(),
            },
            None if !self.cannot_place.is_empty() => {
                format!("waiting: jobs cannot be placed: {}", self.cannot_place)
            }
            None => "waiting".into(),
        })
    }

    fn jobs(&self, only: Option<i64>, project: Option<&String>) -> Res<Vec<Job>> {
        let mut query = self.db.prepare_cached(
            "SELECT id, command, outcome, submitter, project, source, result, delivered, machine, paths, part,
               (SELECT json_group_array(json_object('attempt', attempt, 'machine', name, 'how', how, 'exit', exit,
                  'run_ms', run_ms, 'peak_mb', peak_mb) ORDER BY attempt)
                FROM attempts JOIN nodes ON nodes.id = attempts.machine WHERE job = jobs.id)
             FROM jobs
             WHERE id IN (SELECT id FROM jobs WHERE id = ?1
               UNION ALL SELECT id FROM jobs WHERE ?1 IS NULL AND closed IS NULL AND ifnull(project = ?3, TRUE)
               UNION ALL SELECT * FROM (SELECT id FROM jobs
                 WHERE ?1 IS NULL AND ?3 IS NULL AND closed IS NOT NULL ORDER BY closed DESC LIMIT ?2)
               UNION ALL SELECT * FROM (SELECT id FROM jobs
                 WHERE ?1 IS NULL AND project = ?3 AND closed IS NOT NULL ORDER BY closed DESC LIMIT ?2))
             ORDER BY id",
        )?;
        let mut rows = query.query(params![only, CLOSED_JOBS_SHOWN, project])?;
        let mut jobs = Vec::new();
        while let Some(row) = rows.next()? {
            let id: i64 = row.get(0)?;
            let (command, source): (String, Option<String>) = (row.get(1)?, row.get(5)?);
            let outcome: Option<String> = row.get(2)?;
            let attempts: Vec<PastAttempt> = serde_json::from_str(&row.get::<_, String>(11)?)?;
            let mut job = Job {
                job: id,
                command: command_of(&command, row.get(10)?)?,
                closed: outcome.is_some(),
                state: outcome.unwrap_or_default(),
                submitter: row.get(3)?,
                project: row.get(4)?,
                source: source.map(|s| serde_json::from_str(&s)).transpose()?,
                result: row.get(6)?,
                delivered: row.get(7)?,
                attempt: attempts.last().map(|last| last.attempt),
                attempts,
                placed_seconds_ago: None,
                output: None,
                tail: None,
            };
            if let Some(alloc) = self.state.alloc.iter().find(|a| a.spec.id == id) {
                job.state = format!("placed on {}", self.name(alloc.node())?);
                let mut nodes = self.state.nodes.iter();
                let has_gpu = nodes.any(|n| n.id == alloc.node() && n.cap.vram_mb > 0);
                if has_gpu && alloc.parts[0].demand.vram_mb == 0 {
                    job.state += " (GPU hidden without --vram-mb)";
                }
                job.attempt = Some(alloc.spec.attempts);
                let ago = wire::now_ms(self.scale).saturating_sub(alloc.since);
                job.placed_seconds_ago = Some(ago / SECOND_MS);
            } else if !job.closed {
                let paths: Vec<String> = serde_json::from_str(&row.get::<_, String>(9)?)?;
                job.state = self.why_it_waits(id, row.get(8)?, &paths)?;
            }
            jobs.push(job);
        }
        Ok(jobs)
    }

    fn forget_old_history(&self) -> Res<()> {
        let now = wire::now_ms(self.scale);
        let cutoff = now.saturating_sub(self.settings.keep_results_days * DAY_MS);
        for (job, _, path) in self.outputs()? {
            still_alive()?;
            let old = "SELECT EXISTS (SELECT 1 FROM jobs WHERE id = ?1 AND closed < ?2)";
            let old: bool = self.db.query_row(old, [job, cutoff as i64], |r| r.get(0))?;
            if old {
                std::fs::remove_file(path)?;
            }
        }
        let old = wire::now_ms(1).saturating_sub(self.settings.keep_results_days * DAY_MS) / 1000;
        let mut unneeded = Vec::new();
        for (name, commit, made) in code::stored(&self.store)? {
            still_alive()?;
            if made > old {
                continue;
            }
            let needed: bool = self.db.query_row(
                "SELECT EXISTS (SELECT 1 FROM jobs WHERE closed IS NULL AND source ->> 'commit' = ?1)
                     OR EXISTS (SELECT 1 FROM jobs WHERE result = ?1 AND delivered = 0 AND result IS NOT NULL)
                     OR EXISTS (SELECT 1 FROM jobs WHERE source ->> 'commit' = ?1 AND delivered = 0 AND result IS NOT NULL)",
                [&commit],
                |r| r.get(0),
            )?;
            if !needed {
                unneeded.push(name);
            }
        }
        still_alive()?;
        code::forget(&self.store, &unneeded)
    }
}

fn serve(
    stream: TcpStream,
    access: &Access,
    (store, shelf): (&Path, &Shelf),
    queue: Sender<(Request, Sender<Answer>)>,
) -> Res<()> {
    stream.set_read_timeout(Some(TIMEOUT))?;
    stream.set_write_timeout(Some(TIMEOUT))?;
    let caller = access
        .look_up(stream.peer_addr()?, stream.local_addr()?)
        .inspect_err(|e| {
            println!("a caller got no answer: {e}");
        })?;
    let only_worker = match caller {
        Ok(worker) => worker,
        Err(why) => return Answer::refusal(why).send(&stream),
    };
    let mut input = BufReader::new(stream.try_clone()?);
    let mut request = match wire::read_request(&mut input) {
        Ok(request) => request,
        Err(e) => return Answer::refusal(&format!("not understood: {e}")).send(&stream),
    };
    if let (Some(name), Some(worker)) = (only_worker, request.worker())
        && name != worker
    {
        let why = format!("the worker on this machine must be called {name}");
        return Answer::refusal(&why).send(&stream);
    }
    let mut part = None;
    match &mut request {
        Request::Git(Git { service }) => {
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
    let port = settings.address()?.port();
    let unit = format!("cariboucoordinator-{port}.service");
    let files = format!("LimitNOFILE={OPEN_FILES}");
    service::start(settings, &unit, &["coordinator", "here"], &files)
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
    let address = settings.address()?;
    let access = Access::on(address.ip())?;
    let listener = TcpListener::bind(address)?;
    let mut coordinator = Coordinator::open(settings)?;
    let (sender, requests) = mpsc::channel();
    let (store, shelf) = (coordinator.store.clone(), coordinator.shelf.clone());
    std::thread::spawn(move || {
        for stream in listener.incoming().flatten() {
            let (queue, store) = (sender.clone(), store.clone());
            let (access, shelf) = (access.clone(), shelf.clone());
            std::thread::spawn(move || {
                let _ = serve(stream, &access, (&store, &shelf), queue);
            });
        }
    });
    let beat = coordinator.beat();
    let mut ticked = Instant::now();
    let mut cleaned: Option<Instant> = None;
    let mut held: Vec<Held> = Vec::new();
    println!("coordinator ready on {address}");
    service::ready(
        &format!("at {address}"),
        coordinator.config.hang_limit / coordinator.scale,
    )?;
    loop {
        still_alive()?;
        if cleaned.is_none_or(|t| t.elapsed() > Duration::from_millis(DAY_MS)) {
            survive("old history not deleted", coordinator.forget_old_history())?;
            let (data, store) = (coordinator.data.clone(), coordinator.store.clone());
            let full = coordinator.disk_full;
            std::thread::spawn(move || {
                if !full && let Err(e) = database::back_up(&data) {
                    println!("the database was not backed up: {e}");
                }
                if let Err(e) = code::delete_unneeded(&store) {
                    println!("unneeded code and results not deleted: {e}");
                }
            });
            cleaned = Some(Instant::now());
        }
        if ticked.elapsed() >= beat {
            coordinator.look_at_disk();
            coordinator.unsettled = true;
            ticked = Instant::now();
        }
        if coordinator.unsettled {
            coordinator.settle()?;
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
        let first = match requests.recv_timeout(wait) {
            Ok(first) => first,
            Err(RecvTimeoutError::Timeout) => continue,
            Err(e) => return Err(e.into()),
        };
        let arrived: Vec<_> = std::iter::once(first).chain(requests.try_iter()).collect();
        for (request, reply) in arrived {
            if matches!(request, Request::News(_) | Request::Follow(_)) {
                survive("paths not noted", coordinator.note_paths(&request))?;
                held.push(Held {
                    request,
                    reply,
                    since: Instant::now(),
                });
            } else {
                let _ = reply.send(answer(coordinator.handle(request))?);
            }
        }
    }
}
