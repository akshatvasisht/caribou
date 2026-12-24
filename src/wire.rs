use serde_json::Value;
use std::io::{BufRead, BufReader, Error, ErrorKind, Read, Write};
use std::net::{TcpStream, ToSocketAddrs};
use std::path::{Path, PathBuf};
use std::process::Command;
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

/// The coordinator answered, and the answer was no.
#[derive(Debug)]
pub struct Refused(String);

impl std::fmt::Display for Refused {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Refused {}

/// For a wait that repeats: says why the first time only.
pub fn say_once(told: &mut bool, what: &str) {
    if !std::mem::replace(told, true) {
        eprintln!("pool: {what}");
    }
}

const MAX_MESSAGE: u64 = 1 << 20;
const TIMEOUT: Duration = Duration::from_secs(5);
/// The longest the coordinator keeps a request for news open.
pub const HOLD: Duration = Duration::from_secs(20);
pub const DAY_MS: u64 = 24 * 60 * 60 * 1000;

#[derive(Clone)]
pub struct Settings {
    json: Value,
    dir: PathBuf,
    file: PathBuf,
}

impl Settings {
    pub fn load() -> Res<Settings> {
        let path = std::env::var("POOL_SETTINGS").or_else(|_| {
            std::env::var("HOME").map(|home| format!("{home}/.config/pool/settings.json"))
        })?;
        let text = std::fs::read_to_string(&path).map_err(|e| format!("{path}: {e}"))?;
        let file = Path::new(&path).canonicalize()?;
        let dir = file.parent().unwrap_or(Path::new("/")).into();
        Ok(Settings {
            json: serde_json::from_str(&text)?,
            dir,
            file,
        })
    }
    pub fn file(&self) -> &Path {
        &self.file
    }
    pub fn default_job(&self) -> &Value {
        &self.json["default_job"]
    }
    pub fn num(&self, key: &str) -> Res<u64> {
        self.json[key]
            .as_u64()
            .ok_or(format!("settings: {key} must be a whole number").into())
    }
    pub fn overrides(&self, machine: &str) -> Option<&serde_json::Map<String, Value>> {
        self.json["machines"][machine].as_object()
    }
    pub fn text(&self, key: &str) -> Res<&str> {
        self.json[key]
            .as_str()
            .ok_or(format!("settings: {key} is missing").into())
    }
    /// How long to wait before asking again.
    pub fn pause(&self) -> Duration {
        Duration::from_millis(1000 / self.num("time_scale").unwrap_or(1).max(1))
    }
    pub fn path(&self, key: &str) -> Res<PathBuf> {
        Ok(self.dir.join(self.text(key)?))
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

/// Busy and total processor time of the whole machine.
pub fn machine_time() -> (u64, u64) {
    let text = std::fs::read_to_string("/proc/stat").unwrap_or_default();
    let line = text.lines().next().unwrap_or("");
    let ticks: Vec<u64> = line
        .split_whitespace()
        .skip(1)
        .take(8)
        .filter_map(|n| n.parse().ok())
        .collect();
    let total = ticks.iter().sum();
    let idle: u64 = ticks.iter().skip(3).take(2).sum();
    (total - idle, total)
}

pub fn disk_free_mb(folder: &Path) -> Res<u64> {
    let out = Command::new("df")
        .args(["--output=avail", "--block-size=1M"])
        .arg(folder)
        .output()?;
    let text = String::from_utf8(out.stdout)?;
    Ok(text.lines().last().unwrap_or("").trim().parse()?)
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
    let listen = settings.text("listen")?;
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
