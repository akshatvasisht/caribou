use crate::kernel::State;
use crate::wire::{self, Res};
use rusqlite::{Connection, ErrorCode, OptionalExtension, params};
use std::fs::File;
use std::path::Path;

/// Only add to the end: a database is known by the steps it has had. A saved state of another form needs a step too,
/// which may convert it. If it cannot be read after its step, the jobs in it are closed.
const STEPS: &[&str] = &["
  CREATE TABLE IF NOT EXISTS state (one INTEGER PRIMARY KEY CHECK (one = 1), json TEXT NOT NULL,
    last_event INTEGER NOT NULL);
  CREATE TABLE IF NOT EXISTS events (id INTEGER PRIMARY KEY, now INTEGER NOT NULL, event TEXT NOT NULL);
  CREATE TABLE IF NOT EXISTS nodes (id INTEGER PRIMARY KEY, name TEXT UNIQUE NOT NULL,
    joins INTEGER NOT NULL DEFAULT 0);
  CREATE TABLE IF NOT EXISTS jobs (id INTEGER PRIMARY KEY, request TEXT UNIQUE NOT NULL,
    submitter TEXT NOT NULL, project TEXT NOT NULL, command TEXT NOT NULL, part INTEGER, source TEXT, tree TEXT,
    submitted INTEGER NOT NULL, outcome TEXT, closed INTEGER,
    machine INTEGER, paths TEXT NOT NULL DEFAULT '[]', result TEXT, delivered INTEGER NOT NULL DEFAULT 0);
  CREATE TABLE IF NOT EXISTS attempts (job INTEGER NOT NULL, attempt INTEGER NOT NULL,
    machine INTEGER NOT NULL, ended INTEGER NOT NULL, how TEXT NOT NULL,
    fault TEXT, exit INTEGER, run_ms INTEGER,
    cpu_ms INTEGER, peak_mb INTEGER, PRIMARY KEY (job, attempt)) WITHOUT ROWID;
  CREATE INDEX IF NOT EXISTS attempts_there ON attempts (machine, ended);
  CREATE INDEX IF NOT EXISTS attempts_how ON attempts (machine, how, ended);
  CREATE INDEX IF NOT EXISTS jobs_owed ON jobs (result) WHERE result IS NOT NULL AND delivered = 0;
  CREATE INDEX IF NOT EXISTS jobs_owed_code ON jobs (source ->> 'commit')
    WHERE result IS NOT NULL AND delivered = 0;
  CREATE INDEX IF NOT EXISTS jobs_closed ON jobs (closed);
  CREATE INDEX IF NOT EXISTS jobs_alike ON jobs (project, command, closed);
  CREATE INDEX IF NOT EXISTS jobs_same ON jobs (tree, command, part) WHERE tree IS NOT NULL;",
  "ALTER TABLE nodes ADD COLUMN drained INTEGER NOT NULL DEFAULT 0;",
  "CREATE INDEX jobs_of ON jobs (project, closed);"];

pub const BROKEN: &str = "broken-database-";
const DATABASE: &str = "caribou.db";
const BACKUP: &str = "caribou-backup.db";

/// Only the saved state says what runs where. Without it a job could be handed out twice, so all are closed. Every
/// worker has to join again, and joining stops its jobs.
fn close_open_jobs(db: &Connection, now: u64, how: &str) -> Res<()> {
    db.execute(
        "UPDATE jobs SET closed = ?1, outcome = ?2 WHERE closed IS NULL",
        params![now as i64, how],
    )?;
    Ok(db.execute_batch("DELETE FROM state; DELETE FROM events")?)
}

/// All or nothing, so that after a failure the version that made the database can still use it.
fn upgrade(db: &mut Connection, steps: &[&str], now: u64) -> Res<()> {
    let tx = db.transaction()?;
    let made_by: i32 = tx.query_row("PRAGMA user_version", [], |r| r.get(0))?;
    let tables: i64 = tx.query_row("SELECT count(*) FROM sqlite_schema", [], |r| r.get(0))?;
    let after = |count: usize| wire::fingerprint(&steps[..count].concat());
    let had = match tables {
        0 => Some(0),
        _ => (1..=steps.len()).find(|count| after(*count) == made_by),
    };
    let Some(had) = had else {
        let file = tx.path().unwrap_or("the database");
        return Err(format!(
            "{file} is from another version of caribou: install the newest, or move its folder away"
        )
        .into());
    };
    if had == steps.len() {
        return Ok(());
    }
    for step in &steps[had..] {
        tx.execute_batch(step)?;
    }
    let saved = tx.query_row("SELECT json FROM state", [], |r| r.get(0));
    let saved: Option<String> = saved.optional()?;
    if saved.is_some_and(|state| serde_json::from_str::<State>(&state).is_err()) {
        close_open_jobs(&tx, now, "lost in an upgrade")?;
    }
    tx.pragma_update(None, "user_version", after(steps.len()))?;
    Ok(tx.commit()?)
}

fn use_database(path: &Path, now: u64) -> Res<Connection> {
    let mut db = Connection::open(path)?;
    db.pragma_update(None, "synchronous", "FULL")?;
    let found: String = db.query_row("PRAGMA quick_check(1)", [], |r| r.get(0))?;
    if found != "ok" {
        let code = rusqlite::ffi::Error::new(rusqlite::ffi::SQLITE_CORRUPT);
        return Err(rusqlite::Error::SqliteFailure(code, Some(found)).into());
    }
    upgrade(&mut db, STEPS, now)?;
    db.pragma_update(None, "journal_mode", "WAL")?;
    Ok(db)
}

/// The files SQLite keeps for one database, the main one last.
fn files_of(name: &str) -> [String; 3] {
    ["-wal", "-shm", ""].map(|end| format!("{name}{end}"))
}

fn open_or_set_aside(data: &Path, name: &str, now: u64) -> Res<Option<Connection>> {
    let e = match use_database(&data.join(name), now) {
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

/// What ran or waited may have finished since the backup.
fn restore(data: &Path, now: u64) -> Res<()> {
    if !data.join(BACKUP).exists() {
        return Ok(());
    }
    let Some(db) = open_or_set_aside(data, BACKUP, now)? else {
        return Ok(());
    };
    drop(db);
    let copy = "caribou-restored.db";
    for name in files_of(copy).iter().chain(&files_of(DATABASE)) {
        let _ = std::fs::remove_file(data.join(name));
    }
    std::fs::copy(data.join(BACKUP), data.join(copy))?;
    let db = use_database(&data.join(copy), now)?;
    close_open_jobs(&db, now, "lost with the database")?;
    db.execute_batch("PRAGMA journal_mode = DELETE")?;
    db.close().map_err(|(_, e)| e)?;
    std::fs::rename(data.join(copy), data.join(DATABASE))?;
    println!("history restored from {BACKUP}");
    Ok(())
}

pub fn open(data: &Path, now: u64) -> Res<Connection> {
    if data.join(DATABASE).exists()
        && let Some(db) = open_or_set_aside(data, DATABASE, now)?
    {
        return Ok(db);
    }
    restore(data, now)?;
    use_database(&data.join(DATABASE), now)
}

pub fn back_up(data: &Path) -> Res<()> {
    let part = data.join("caribou-backup.part");
    let _ = std::fs::remove_file(&part);
    let db = Connection::open(data.join(DATABASE))?;
    db.execute("VACUUM INTO ?1", [part.to_str().ok_or("data folder name")?])?;
    File::open(&part)?.sync_all()?;
    Ok(std::fs::rename(part, data.join(BACKUP))?)
}

#[cfg(test)]
mod tests {
    use super::{STEPS, upgrade};
    use crate::wire::Res;
    use rusqlite::Connection;

    /// As the first version left it, with a job that ended and one that runs.
    fn first(state: &str) -> Res<Connection> {
        let db = Connection::open_in_memory()?;
        db.execute_batch(STEPS[0])?;
        db.pragma_update(None, "user_version", 1_955_943_198)?;
        db.execute("INSERT INTO state VALUES (1, ?1, 1)", [state])?;
        db.execute_batch(
            "INSERT INTO nodes VALUES (1, 'a', 3);
             INSERT INTO jobs (id, request, submitter, project, command, submitted, outcome, closed)
             VALUES (7, 'x', '', '', '[]', 0, 'completed', 1), (8, 'y', '', '', '[]', 0, NULL, NULL);",
        )?;
        Ok(db)
    }

    fn jobs(db: &Connection) -> Res<String> {
        let all = "SELECT group_concat(id || ' ' || ifnull(outcome, 'open'), ', ') FROM jobs";
        Ok(db.query_row(all, [], |r| r.get(0))?)
    }

    #[test]
    fn an_upgrade_keeps_the_history_and_closes_only_what_it_cannot_read() -> Res<()> {
        let amounts = r#"{"cores": 1, "ram_mb": 1, "vram_mb": 0, "local": 1}"#;
        let readable = format!(
            r#"{{"nodes": [{{"id": 1, "cap": {amounts}, "mode": "up", "speed": 1}}], "queue": [],
                "alloc": [{{"spec": {{"id": 8, "demand": {amounts}, "each": {amounts}, "attempts": 0}}, "since": 1,
                "parts": [{{"node": 1, "demand": {amounts}, "deadline": 9}}]}}], "next": 9, "clock": 1}}"#
        );
        for (state, after, states) in [
            (readable.as_str(), "7 completed, 8 open", 1),
            ("{}", "7 completed, 8 lost in an upgrade", 0),
        ] {
            let mut db = first(state)?;
            upgrade(&mut db, STEPS, 2)?;
            assert_eq!(jobs(&db)?, after);
            let left = "SELECT count(*) FROM state";
            assert_eq!(db.query_row(left, [], |r| r.get(0)), Ok(states));
            let joins = "SELECT joins + drained FROM nodes";
            assert_eq!(db.query_row(joins, [], |r| r.get(0)), Ok(3));
            upgrade(&mut db, STEPS, 3)?;
        }
        Ok(())
    }

    #[test]
    fn a_failed_upgrade_changes_nothing_and_an_older_version_refuses_a_newer_database() -> Res<()> {
        let mut db = first("{}")?;
        assert!(upgrade(&mut db, &[STEPS, &["no SQL"]].concat(), 2).is_err());
        assert_eq!(jobs(&db)?, "7 completed, 8 open");
        upgrade(&mut db, &STEPS[..1], 2)?;
        upgrade(&mut db, STEPS, 2)?;
        assert!(upgrade(&mut db, &STEPS[..1], 2).is_err());
        Ok(())
    }
}
