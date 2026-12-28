use crate::access::Access;
use crate::protocol::{Ask, Request};
use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::HashMap;
use std::io::{BufRead, BufReader, Error, ErrorKind, Read, Write};
use std::net::{SocketAddr, TcpStream, ToSocketAddrs};
use std::num::{NonZeroU32, NonZeroU64};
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
        eprintln!("caribou: {what}");
    }
}

pub const TIMEOUT: Duration = Duration::from_secs(5);
pub const HOLD: Duration = Duration::from_secs(20);
pub const STALLED: Duration = Duration::from_secs(600);
pub const SECOND_MS: u64 = 1000;
pub const MINUTE_MS: u64 = 60 * SECOND_MS;
pub const DAY_MS: u64 = 24 * 60 * MINUTE_MS;
pub const MB: u64 = 1 << 20;

const LONGEST_REQUEST: u64 = MB;
pub const OUTPUT_BYTES: u64 = 128 * 1024;
const LONGEST_JSON_ESCAPE: u64 = "\\u0000".len() as u64;
const _: () = assert!(OUTPUT_BYTES * LONGEST_JSON_ESCAPE < LONGEST_REQUEST);

pub const SETTINGS_VARIABLE: &str = "CARIBOU_SETTINGS";
const DEFAULTS: &str = include_str!("../defaults.json");

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Settings {
    /// None if there is no such file: every setting has a default.
    #[serde(skip)]
    pub file: Option<PathBuf>,
    pub listen: String,
    pub kernel: PathBuf,
    pub data: PathBuf,
    pub keep_results_days: u64,
    pub keep_unused_copies_days: u64,
    pub largest_transfer_mb: u64,
    pub most_time_saving_percent: NonZeroU32,
    pub give_up_after_failures: NonZeroU64,
    pub give_up_after_lost_machines: NonZeroU64,
    pub first_retry_after_seconds: u64,
    pub avoid_bad_machine_minutes: u64,
    pub largest_clock_error_seconds: u64,
    pub keep_machine_clear_after_minutes: u64,
    pub ram_reserve_mb: u64,
    pub disk_reserve_mb: u64,
    pub equal_load_or_speed_within_percent: NonZeroU64,
    pub learn_from_runs: u64,
    pub spare_memory_percent: u64,
    pub default_job: DefaultJob,
    pub owner_gone_after_minutes: u64,
    pub machines: HashMap<String, MachineSettings>,
    /// Tests speed the clock up with this.
    #[serde(default = "real_time")]
    pub time_scale: NonZeroU64,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DefaultJob {
    pub cores: NonZeroU64,
    pub ram_mb: NonZeroU64,
    pub vram_mb: u64,
}

#[derive(Clone, Default, Deserialize)]
#[serde(deny_unknown_fields, default)]
pub struct MachineSettings {
    pub yields_to_owner: bool,
    pub cores: Option<u64>,
    pub ram_mb: Option<u64>,
    pub vram_mb: Option<u64>,
}

fn real_time() -> NonZeroU64 {
    NonZeroU64::MIN
}

impl Settings {
    pub fn load() -> Res<Settings> {
        let home = std::env::var("HOME")?;
        let usual = format!("{home}/.config/caribou/settings.json");
        let path = match std::env::var(SETTINGS_VARIABLE) {
            Ok(named) => named,
            Err(_) if Path::new(&usual).exists() => usual,
            Err(_) => return Settings::parse("{}", &home),
        };
        let read = || -> Res<Settings> {
            let mut settings = Settings::parse(&std::fs::read_to_string(&path)?, &home)?;
            settings.file = Some(Path::new(&path).canonicalize()?);
            Ok(settings)
        };
        read().map_err(|e| format!("{path}: {e}").into())
    }
    fn parse(own: &str, home: &str) -> Res<Settings> {
        let mut all: serde_json::Map<String, Value> = serde_json::from_str(DEFAULTS)?;
        let kernel = std::env::current_exe()?.with_file_name("cariboukernel");
        all.insert("kernel".into(), serde_json::to_value(kernel)?);
        all.insert("data".into(), format!("{home}/.local/share/caribou").into());
        for (key, value) in serde_json::from_str::<serde_json::Map<String, Value>>(own)? {
            match (all.get_mut(&key), value) {
                (Some(Value::Object(usual)), Value::Object(own)) => usual.extend(own),
                (_, value) => drop(all.insert(key, value)),
            }
        }
        let settings: Settings = serde_json::from_value(all.into())?;
        if settings.most_time_saving_percent.get() > 100 {
            return Err("most_time_saving_percent is over 100".into());
        }
        if !settings.kernel.is_absolute() || !settings.data.is_absolute() {
            return Err("kernel and data need full paths, which start with /".into());
        }
        Ok(settings)
    }
    pub fn address(&self) -> Res<SocketAddr> {
        let mut found = self.listen.to_socket_addrs()?;
        Ok(found.next().ok_or("bad listen address")?)
    }
    pub fn pause(&self) -> Duration {
        Duration::from_millis(SECOND_MS / self.time_scale)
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
    /// Either clock can stand still while the machine sleeps.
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

/// `println!` crashes if its reader, such as `head`, has gone.
pub fn say(text: &str) -> Res<()> {
    Ok(writeln!(std::io::stdout(), "{text}")?)
}

pub fn text_to_bytes(text: &str) -> Vec<u8> {
    text.chars().map(|c| c as u8).collect()
}

pub fn fingerprint(text: &str) -> i32 {
    let mix = |sum: i32, byte| sum.wrapping_mul(31).wrapping_add(i32::from(byte));
    text.bytes().fold(1, mix)
}

/// Another version could take a message for something else, or not understand the reply to one that counted.
pub fn version() -> i32 {
    fingerprint(include_str!("protocol.rs"))
}

pub fn read_request(input: &mut impl BufRead) -> Res<Request> {
    let message = read_message(&mut input.take(LONGEST_REQUEST))?;
    if message.get("version").is_some_and(|v| *v != version()) {
        return Err("the coordinator runs another version of caribou than this machine".into());
    }
    Ok(serde_json::from_value(message)?)
}

fn read_message(input: &mut impl BufRead) -> Res<Value> {
    let mut line = String::new();
    input.read_line(&mut line).map_err(|e| match e.kind() {
        ErrorKind::WouldBlock => Error::other("the coordinator took too long to answer"),
        _ => e,
    })?;
    if !line.ends_with('\n') {
        return Err(Error::new(ErrorKind::UnexpectedEof, "the connection was cut off").into());
    }
    Ok(serde_json::from_str(&line)?)
}

pub fn write(mut stream: &TcpStream, message: &impl Serialize) -> Res<()> {
    let line = serde_json::to_string(message)? + "\n";
    Ok(stream.write_all(line.as_bytes())?)
}

pub fn write_request(stream: &TcpStream, request: &Request) -> Res<()> {
    let mut message = serde_json::to_value(request)?;
    message["version"] = version().into();
    write(stream, &message)
}

/// Made by `reply` or `refusal` alone, so that a reply always fits its request.
pub struct Answer(Value);

impl Answer {
    pub fn reply<A: Ask>(reply: A::Reply) -> Res<Answer> {
        Ok(Answer(serde_json::to_value(reply)?))
    }
    pub fn refusal(why: &str) -> Answer {
        Answer(serde_json::json!({ "error": why }))
    }
    pub fn send(&self, stream: &TcpStream) -> Res<()> {
        write(stream, &self.0)
    }
}

pub fn connect(settings: &Settings) -> Res<TcpStream> {
    let address = settings.address()?;
    let failed = |e: &dyn std::fmt::Display| Error::other(format!("coordinator at {address}: {e}"));
    let stream = TcpStream::connect_timeout(&address, TIMEOUT)
        .map_err(|e| failed(&format!("{e}. To start it there: caribou coordinator")))?;
    Access::check_coordinator(&stream).map_err(|e| failed(&e))?;
    stream.set_read_timeout(Some(TIMEOUT))?;
    stream.set_write_timeout(Some(TIMEOUT))?;
    Ok(stream)
}

/// Fails with an `io::Error` only when it is unknown whether the request arrived.
pub fn call<A: Ask>(settings: &Settings, ask: &A) -> Res<A::Reply> {
    let request = ask.clone().into();
    if serde_json::to_string(&request)?.len() as u64 >= LONGEST_REQUEST {
        return Err("the command is too long to send".into());
    }
    let stream = connect(settings)?;
    if matches!(request, Request::News(_) | Request::Follow(_)) {
        stream.set_read_timeout(Some(HOLD + TIMEOUT))?;
    }
    write_request(&stream, &request)?;
    read_reply(&mut BufReader::new(&stream))
}

/// The request must be safe to repeat, since an answer that was lost is asked for again.
pub fn insist<T>(settings: &Settings, ask: impl Fn() -> Res<T>) -> Res<T> {
    let mut told = false;
    loop {
        match ask() {
            Err(e) if e.is::<Error>() => {
                say_once(&mut told, &format!("no answer yet, still trying: {e}"));
                std::thread::sleep(settings.pause());
            }
            done => return done,
        }
    }
}

pub fn read_reply<T: DeserializeOwned>(input: &mut impl BufRead) -> Res<T> {
    let reply = read_message(input)?;
    match reply["error"].as_str() {
        Some(e) => Err(Refused(e.into()).into()),
        None => Ok(serde_json::from_value(reply)?),
    }
}

#[cfg(test)]
mod tests {
    use super::{Res, Settings, Stamp, read_request};

    #[test]
    fn the_clock_that_moved_further_counts() -> Res<()> {
        let now = Stamp::now()?;
        for (up, wall) in [(1000, 0), (0, 1000)] {
            let then = Stamp {
                up: now.up - up,
                wall: now.wall - wall,
            };
            assert!(then.elapsed(1)? >= 1000);
        }
        Ok(())
    }

    #[test]
    fn an_unknown_or_impossible_setting_is_refused() {
        let refusal = |more: &str| {
            let text = format!(r#"{{"listen": "", "data": "/d"{more}}}"#);
            Settings::parse(&text, "/home/me")
                .err()
                .map(|e| e.to_string())
        };
        for (more, why) in [
            (r#", "kernel": "~/k""#, "full paths"),
            (
                r#", "kernel": "/k", "machines": {"a": {"core": 2}}"#,
                "unknown field `core`",
            ),
            (
                r#", "kernel": "/k", "default_job": {"ram": 2}"#,
                "unknown field `ram`",
            ),
            (
                r#", "kernel": "/k", "most_time_saving_percent": 101"#,
                "over 100",
            ),
            (
                r#", "kernel": "/k", "give_up_after_failures": 0"#,
                "nonzero",
            ),
        ] {
            assert!(refusal(more).is_some_and(|e| e.contains(why)), "{why}");
        }
        assert_eq!(refusal(r#", "kernel": "/k""#), None);
    }

    #[test]
    fn a_part_of_the_default_job_may_be_set() -> Res<()> {
        let own = r#"{"data": "/d", "kernel": "/k", "default_job": {"ram_mb": 2048}}"#;
        let job = Settings::parse(own, "/home/me")?.default_job;
        assert_eq!((job.cores.get(), job.ram_mb.get()), (1, 2048));
        Ok(())
    }

    #[test]
    fn a_misspelt_or_cut_off_message_is_refused() {
        let refusal = |text: &str| {
            read_request(&mut text.as_bytes())
                .err()
                .map(|e| e.to_string())
        };
        let misspelt = refusal("{\"do\": \"cancel\", \"jbo\": 1}\n");
        assert!(misspelt.is_some_and(|e| e.contains("missing field `job`")));
        assert!(refusal(r#"{"do": "cancel", "job": 1}"#).is_some());
        assert_eq!(refusal("{\"do\": \"cancel\", \"job\": 1}\n"), None);
        let older = refusal("{\"do\": \"cancel\", \"job\": 1, \"version\": 1}\n");
        assert!(older.is_some_and(|e| e.contains("another version")));
    }
}
