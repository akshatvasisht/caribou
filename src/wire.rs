use serde_json::Value;
use std::io::{BufRead, BufReader, ErrorKind, Read, Write};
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

const MAX_MESSAGE: u64 = 1 << 20;

#[derive(Clone)]
pub struct Settings {
    json: Value,
    dir: PathBuf,
    file: PathBuf,
}

impl Settings {
    pub fn load() -> Res<Settings> {
        let path = std::env::var("POOL_SETTINGS").unwrap_or("settings.json".into());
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
    pub fn num(&self, key: &str) -> Res<u64> {
        let value = key.split('.').fold(&self.json, |v, k| &v[k]);
        value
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

/// One character per byte, so output that is not valid text survives JSON unchanged.
pub fn bytes_to_text(bytes: &[u8]) -> String {
    bytes.iter().map(|b| char::from(*b)).collect()
}

pub fn text_to_bytes(text: &str) -> Vec<u8> {
    text.chars().map(|c| c as u8).collect()
}

pub fn read_message(stream: &TcpStream) -> Res<Value> {
    let mut line = String::new();
    BufReader::new(stream.take(MAX_MESSAGE)).read_line(&mut line)?;
    if !line.ends_with('\n') {
        return Err(std::io::Error::new(ErrorKind::UnexpectedEof, "incomplete message").into());
    }
    Ok(serde_json::from_str(&line)?)
}

pub fn write_message(mut stream: &TcpStream, message: &Value) -> Res<()> {
    Ok(stream.write_all(format!("{message}\n").as_bytes())?)
}

pub fn call(settings: &Settings, message: &Value) -> Res<Value> {
    let timeout = Duration::from_secs(5);
    let listen = settings.text("listen")?;
    let address = listen
        .to_socket_addrs()?
        .next()
        .ok_or("bad listen address")?;
    let stream = TcpStream::connect_timeout(&address, timeout)
        .map_err(|e| format!("coordinator at {listen}: {e}"))?;
    stream.set_read_timeout(Some(timeout))?;
    stream.set_write_timeout(Some(timeout))?;
    write_message(&stream, message)?;
    let reply = read_message(&stream)?;
    match reply["error"].as_str() {
        Some(e) => Err(e.into()),
        None => Ok(reply),
    }
}
