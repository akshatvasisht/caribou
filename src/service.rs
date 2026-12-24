use crate::wire::{Res, SECOND_MS, SETTINGS_VARIABLE, Settings};
use std::os::unix::net::UnixDatagram;
use std::process::Command;

pub fn systemctl(args: &[&str]) -> Res<String> {
    let out = Command::new("systemctl")
        .arg("--user")
        .args(args)
        .output()?;
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Fails when systemd does not answer, since that is not the same as nothing running.
pub fn running_units(patterns: &[String]) -> Res<Vec<String>> {
    let out = Command::new("systemctl")
        .args(["--user", "list-units", "--plain", "--no-legend"])
        .arg("--state=active,activating,deactivating")
        .args(patterns)
        .output()?;
    if !out.status.success() {
        let said = String::from_utf8_lossy(&out.stderr);
        return Err(format!("systemctl: {}", said.trim()).into());
    }
    let text = String::from_utf8(out.stdout)?;
    let names = text.lines().filter_map(|l| l.split_whitespace().next());
    Ok(names.map(String::from).collect())
}

/// Does nothing when systemd did not start this program.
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
pub fn start(settings: &Settings, unit: &str, args: &[&str]) -> Res<()> {
    let state = systemctl(&["is-active", unit])?;
    if ["active", "activating"].contains(&state.trim()) {
        return Err(format!("{unit} is already running").into());
    }
    let hang = settings.restart_after_silent_seconds * SECOND_MS / settings.time_scale.get();
    let ready = Command::new("systemd-run")
        .args(["--user", "--quiet", "--collect", "--same-dir"])
        .args(["--service-type=notify", "--property=Restart=always"])
        .args([
            "--property=RestartSec=1",
            "--property=StartLimitIntervalSec=0",
        ])
        .arg("--property=WatchdogSignal=SIGKILL")
        .arg(format!("--property=WatchdogSec={hang}ms"))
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
    let where_to = format!("log: journalctl --user -u {unit}\nstop: systemctl --user stop {unit}");
    if !ready {
        return Err(format!("not ready yet, and it keeps trying\n{where_to}").into());
    }
    println!("started\n{where_to}");
    Ok(())
}
