use crate::tool;
use crate::wire::{Res, SETTINGS_VARIABLE, Settings, TIMEOUT, say};
use std::os::unix::net::UnixDatagram;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

/// How long a program may hang before it knows `Config.hangLimit`, which a worker is told when it joins.
const FIRST_LIMIT: Duration = TIMEOUT.saturating_mul(10);

pub fn systemctl(args: &[&str]) -> Res<String> {
    let out = Command::new("systemctl")
        .arg("--user")
        .args(args)
        .env_remove("NOTIFY_SOCKET")
        .output()?;
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Fails when systemd does not answer, since that is not the same as nothing running. A failed unit is
/// listed only while something in it could not be killed.
pub fn running_units(patterns: &[String]) -> Res<Vec<String>> {
    let mut args = vec!["--user", "list-units", "--plain", "--no-legend"];
    args.push("--state=active,activating,deactivating,failed");
    args.extend(patterns.iter().map(String::as_str));
    let text = tool::ask("systemctl", &args, TIMEOUT)?.ok_or("systemctl is missing")?;
    let names = text.lines().filter_map(|l| l.split_whitespace().next());
    Ok(names.map(String::from).collect())
}

pub fn tell_systemd(message: &str) -> Res<()> {
    if let Ok(socket) = std::env::var("NOTIFY_SOCKET") {
        UnixDatagram::unbound()?.send_to(message.as_bytes(), socket)?;
    }
    Ok(())
}

/// From now on systemd kills this program if it goes that long without calling `still_alive`.
pub fn ready(status: &str, limit_ms: u64) -> Res<()> {
    let limit = limit_ms * 1000;
    tell_systemd(&format!("READY=1\nSTATUS={status}\nWATCHDOG_USEC={limit}"))
}

pub fn still_alive() -> Res<()> {
    tell_systemd("WATCHDOG=1")
}

/// systemd would take a `%` or a backslash in a unit file for something else.
pub fn quoted(text: &str) -> String {
    let text = text.replace('\\', "\\\\").replace('"', "\\\"");
    format!("\"{}\"", text.replace('%', "%%"))
}

/// systemd starts it again when it ends, and after a reboot.
pub fn start(settings: &Settings, unit: &str, args: &[&str], more: &str) -> Res<()> {
    let where_to =
        format!("log: journalctl --user -u {unit}\nstop: systemctl --user disable --now {unit}");
    let state = || systemctl(&["is-active", unit]);
    let not_ready = || {
        if state()?.trim() != "activating" {
            return Err(
                "systemd did not start it: caribou needs systemd and a user who is logged in"
                    .into(),
            );
        }
        let own = format!("_SYSTEMD_USER_UNIT={unit}");
        let last = ["--user", "--lines=3", "--output=cat", &own];
        let last = Command::new("journalctl").args(last).output();
        let last = last.map_or(Vec::new(), |out| out.stdout);
        let last = String::from_utf8_lossy(&last);
        Err(format!("not ready yet, and it keeps trying\n{last}{where_to}").into())
    };
    match state()?.trim() {
        "active" => {
            return say(&format!(
                "already running, with the settings from when it started\n{where_to}"
            ));
        }
        "activating" => return not_ready(),
        _ => {}
    }
    let file = settings.data.join(unit);
    let path = format!("PATH={}", std::env::var("PATH")?);
    let chosen = settings.file.iter().map(|file| {
        let chosen = format!("{SETTINGS_VARIABLE}={}", file.display());
        format!("Environment={}\n", quoted(&chosen))
    });
    let chosen: String = chosen.collect();
    let text = format!(
        "[Unit]\nStartLimitIntervalSec=0\n[Service]\nType=notify\nRestart=always\nRestartSec=1\n\
         WatchdogSignal=SIGKILL\nWatchdogSec={}ms\n{more}\nEnvironment={}\n{chosen}WorkingDirectory=-{}/\n\
         ExecStart={} {}\n[Install]\nWantedBy=default.target\n",
        FIRST_LIMIT.as_millis() as u64 / settings.time_scale,
        quoted(&path),
        std::env::current_dir()?
            .display()
            .to_string()
            .replace('%', "%%"),
        quoted(&std::env::current_exe()?.display().to_string()),
        args.join(" "),
    );
    std::fs::create_dir_all(&settings.data)?;
    std::fs::write(&file, text)?;
    let ask = |args: &[&str]| {
        Command::new("systemctl")
            .args(["--user", "--quiet"])
            .args(args)
            .status()
    };
    let file = file.to_str().ok_or("the data folder needs a plain name")?;
    if !ask(&["enable", file])?.success() || !ask(&["start", unit])?.success() {
        return not_ready();
    }
    let said = systemctl(&["show", "--property=StatusText", "--value", unit])?;
    say(&format!("started {}\n{where_to}", said.trim()))?;
    let lingers = Path::new("/var/lib/systemd/linger").join(std::env::var("USER")?);
    if !lingers.exists() {
        say("it runs only while you are logged in; to change that: loginctl enable-linger")?;
    }
    Ok(())
}
