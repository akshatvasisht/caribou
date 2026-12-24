use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Error, ErrorKind, Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

pub type Res<T> = Result<T, Box<dyn std::error::Error + Send + Sync>>;

#[derive(Debug)]
pub struct Fatal(pub &'static str);

impl std::fmt::Display for Fatal {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl std::error::Error for Fatal {}

/// The exit code when the command did not run to its own end, so that it is not taken for a failing command.
pub const NOT_THE_COMMAND: i32 = 125;

#[derive(Debug)]
pub struct Refused(String);

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Refused {}

pub fn say_once(told: &mut bool, what: &str) {
    if !std::mem::replace(told, true) {
        eprintln!("dhole: {what}");
    }
}

const MAX_MESSAGE: u64 = 1 << 20;
const TIMEOUT: Duration = Duration::from_secs(5);
pub const HOLD: Duration = Duration::from_secs(20);
pub const DAY_MS: u64 = 24 * 60 * 60 * 1000;

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Settings {
    #[serde(skip)]
    pub file: PathBuf,
    pub listen: String,
    pub kernel: PathBuf,
    pub data: PathBuf,
    pub keep_days: u64,
    pub forget_copy_after_days: u64,
    pub largest_result_mb: u64,
    pub saving_percent: u32,
    pub give_up_after: u64,
    pub give_up_after_lost: u64,
    pub retry_after_seconds: u64,
    pub machine_rest_minutes: u64,
    pub clock_error_seconds: u64,
    pub hang_seconds: u64,
    pub suspect_after_heartbeats: u64,
    pub hold_after_minutes: u64,
    pub ram_reserve_mb: u64,
    pub disk_reserve_mb: u64,
    pub load_step_percent: u64,
    pub recent_runs: u64,
    pub spare_memory_percent: u64,
    pub default_job: Needs,
    pub owner_gone_after_minutes: u64,
    pub machines: HashMap<String, Machine>,
    pub time_scale: u64,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Needs {
    pub cores: u64,
    pub ram_mb: u64,
    pub vram_mb: u64,
}

#[derive(Clone, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct Machine {
    pub yields_to_owner: bool,
    pub cores: Option<u64>,
    pub ram_mb: Option<u64>,
    pub vram_mb: Option<u64>,
    pub local: Option<u64>,
}

impl Settings {
    pub fn load() -> Res<Settings> {
        let path = std::env::var("DHOLE_SETTINGS").or_else(|_| {
            std::env::var("HOME").map(|home| format!("{home}/.config/dhole/settings.json"))
        })?;
        let text = std::fs::read_to_string(&path).map_err(|e| format!("{path}: {e}"))?;
        let mut settings: Settings =
            serde_json::from_str(&text).map_err(|e| format!("{path}: {e}"))?;
        settings.file = Path::new(&path).canonicalize()?;
        let folder = settings.file.parent().unwrap_or(Path::new("/"));
        settings.kernel = folder.join(&settings.kernel);
        settings.data = folder.join(&settings.data);
        settings.time_scale = settings.time_scale.max(1);
        settings.load_step_percent = settings.load_step_percent.max(1);
        settings.saving_percent = settings.saving_percent.clamp(1, 100);
        Ok(settings)
    }
    pub fn pause(&self) -> Duration {
        Duration::from_millis(1000 / self.time_scale)
    }
}

fn wall_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_millis() as u64)
}

pub fn now_ms(scale: u64) -> u64 {
    wall_ms() * scale
}

#[derive(Clone, Copy)]
pub struct Stamp {
    up: u64,
    wall: u64,
}

impl Stamp {
    pub fn now() -> Res<Stamp> {
        let text = std::fs::read_to_string("/proc/uptime")?;
        let up: f64 = text.split(' ').next().unwrap_or("").parse()?;
        Ok(Stamp {
            up: (up * 1000.0) as u64,
            wall: wall_ms(),
        })
    }
    /// Uses whichever clock moved further: either one can stand still while the machine sleeps.
    pub fn elapsed(&self, scale: u64) -> Res<u64> {
        let now = Stamp::now()?;
        Ok(now
            .up
            .saturating_sub(self.up)
            .max(now.wall.saturating_sub(self.wall))
            * scale)
    }
}

/// One character per byte, so output that is not valid text survives JSON unchanged.
pub fn bytes_to_text(bytes: &[u8]) -> String {
    bytes.iter().map(|b| char::from(*b)).collect()
}

pub fn text_to_bytes(text: &str) -> Vec<u8> {
    text.chars().map(|c| c as u8).collect()
}

pub fn read_message(input: &mut impl BufRead) -> Res<Value> {
    let mut line = String::new();
    input.take(MAX_MESSAGE).read_line(&mut line)?;
    if !line.ends_with('\n') {
        return Err(Error::new(ErrorKind::UnexpectedEof, "incomplete message").into());
    }
    Ok(serde_json::from_str(&line)?)
}

pub fn write_message(mut stream: &TcpStream, message: &Value) -> Res<()> {
    Ok(stream.write_all(format!("{message}\n").as_bytes())?)
}

pub fn connect(settings: &Settings) -> Res<TcpStream> {
    let listen = &settings.listen;
    let address = listen
        .to_socket_addrs()?
        .next()
        .ok_or("bad listen address")?;
    let stream = TcpStream::connect_timeout(&address, TIMEOUT)
        .map_err(|e| Error::new(e.kind(), format!("coordinator at {listen}: {e}")))?;
    stream.set_read_timeout(Some(TIMEOUT))?;
    stream.set_write_timeout(Some(TIMEOUT))?;
    Ok(stream)
}

/// Fails with an `io::Error` only when it is unknown whether the request arrived.
pub fn call(settings: &Settings, message: &Value) -> Res<Value> {
    let stream = connect(settings)?;
    if message["do"] == "news" {
        stream.set_read_timeout(Some(HOLD + TIMEOUT))?;
    }
    write_message(&stream, message)?;
    read_reply(&mut BufReader::new(&stream))
}

pub fn read_reply(input: &mut impl BufRead) -> Res<Value> {
    let reply = read_message(input)?;
    match reply["error"].as_str() {
        Some(e) => Err(Refused(e.into()).into()),
        None => Ok(reply),
    }
}
