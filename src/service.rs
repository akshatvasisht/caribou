use crate::tool;
use crate::wire::{Res, SECOND_MS, SETTINGS_VARIABLE, Settings, TIMEOUT, say};
use std::os::unix::net::UnixDatagram;
use std::process::Command;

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

pub fn still_alive() -> Res<()> {
    tell_systemd("WATCHDOG=1")
}

/// systemd starts it again when it ends, and kills it first if it does not say often enough that it is
/// still alive.
pub fn start(settings: &Settings, unit: &str, args: &[&str], more: &[&str]) -> Res<()> {
    let where_to = format!("log: journalctl --user -u {unit}\nstop: systemctl --user stop {unit}");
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
    let hang = settings.restart_after_silent_seconds.get() * SECOND_MS / settings.time_scale.get();
    let ready = Command::new("systemd-run")
        .args(["--user", "--quiet", "--collect", "--same-dir"])
        .args(["--service-type=notify", "--property=Restart=always"])
        .args([
            "--property=RestartSec=1",
            "--property=StartLimitIntervalSec=0",
        ])
        .args(more)
        .arg("--property=WatchdogSignal=SIGKILL")
        .arg(format!("--property=WatchdogSec={hang}ms"))
        .arg(format!("--property=TimeoutStartSec={hang}ms"))
        .arg(format!("--unit={unit}"))
        .arg(format!("--setenv=PATH={}", std::env::var("PATH")?))
        .arg(format!(
            "--setenv={SETTINGS_VARIABLE}={}",
            settings.file.display()
        ))
        .arg(std::env::current_exe()?)
        .args(args)
        .status()?
        .success();
    if !ready {
        return not_ready();
    }
    let said = systemctl(&["show", "--property=StatusText", "--value", unit])?;
    say(&format!("started {}\n{where_to}", said.trim()))
}
