use crate::wire::{self, Res};
use rusqlite::{Connection, ErrorCode};
use std::fs::File;
use std::path::Path;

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

pub const BROKEN: &str = "broken-database-";
const BACKUP: &str = "dhole-backup.db";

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
        return Err(format!("{path} is from another version of dhole: move it away").into());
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
    let copy = "dhole-restored.db";
    for name in files_of(copy).iter().chain(&files_of("dhole.db")) {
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
    std::fs::rename(data.join(copy), data.join("dhole.db"))?;
    println!("history restored from {BACKUP}");
    Ok(())
}

pub fn open(data: &Path, now: u64) -> Res<Connection> {
    if data.join("dhole.db").exists()
        && let Some(db) = open_or_set_aside(data, "dhole.db")?
    {
        return Ok(db);
    }
    restore(data, now)?;
    use_database(&data.join("dhole.db"))
}

/// Saves a whole copy of the database, which replaces the last one only once it is on the disk.
pub fn back_up(data: &Path) -> Res<()> {
    let part = data.join("dhole-backup.part");
    let _ = std::fs::remove_file(&part);
    let db = Connection::open(data.join("dhole.db"))?;
    db.execute("VACUUM INTO ?1", [part.to_str().ok_or("data folder name")?])?;
    File::open(&part)?.sync_all()?;
    Ok(std::fs::rename(part, data.join(BACKUP))?)
}
