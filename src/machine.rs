use crate::wire::{Res, Settings, now_ms};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const ASK_AGAIN: Duration = Duration::from_millis(100);
/// A broken driver can leave its own tools waiting for ever.
const GPU_ANSWERS_IN: Duration = Duration::from_secs(20);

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

pub fn memory_mb(what: &str) -> Res<u64> {
    let memory = std::fs::read_to_string("/proc/meminfo")?;
    let kb: Option<u64> = memory
        .lines()
        .find_map(|l| l.strip_prefix(what))
        .and_then(|l| l.trim().trim_end_matches(" kB").parse().ok());
    Ok(kb.ok_or(format!("cannot read {what}"))? / 1024)
}

pub fn largest_gpu_mb() -> Res<u64> {
    let mut sizes = Vec::new();
    match Command::new("nvidia-smi")
        .args(["--query-gpu=memory.total", "--format=csv,noheader,nounits"])
        .output()
    {
        Ok(out) if out.status.success() => {
            let text = String::from_utf8(out.stdout)?;
            sizes.extend(text.lines().filter_map(|l| l.trim().parse::<u64>().ok()));
        }
        Ok(_) => println!("nvidia-smi failed, so NVIDIA cards are not used"),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(e.into()),
    }
    if let Ok(cards) = std::fs::read_dir("/sys/class/drm") {
        for card in cards.flatten() {
            if let Ok(bytes) =
                std::fs::read_to_string(card.path().join("device/mem_info_vram_total"))
            {
                sizes.push(bytes.trim().parse::<u64>()? >> 20);
            }
        }
    }
    Ok(sizes.into_iter().max().unwrap_or(0))
}

/// False only when NVIDIA's own tool is there and cannot reach the cards.
pub fn gpu_answers() -> bool {
    let quiet = Command::new("nvidia-smi")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn();
    let Ok(mut asked) = quiet else {
        return true;
    };
    let begun = Instant::now();
    while begun.elapsed() < GPU_ANSWERS_IN {
        match asked.try_wait() {
            Ok(None) => std::thread::sleep(ASK_AGAIN),
            Ok(Some(status)) => return status.success(),
            Err(_) => return true,
        }
    }
    let _ = asked.kill();
    false
}

/// Bytes in a file or folder, and when any of it last changed.
pub fn measure(path: &Path) -> (u64, SystemTime) {
    let Ok(found) = path.symlink_metadata() else {
        return (0, UNIX_EPOCH);
    };
    let changed = found.modified().unwrap_or(UNIX_EPOCH);
    if !found.is_dir() {
        return (found.len(), changed);
    }
    let entries = std::fs::read_dir(path).into_iter().flatten().flatten();
    let parts = entries.map(|e| measure(&e.path()));
    parts.fold((0, changed), |a, b| (a.0 + b.0, a.1.max(b.1)))
}

/// Whether someone is at this machine's own keyboard and screen, or left only a short time ago.
/// Remote logins do not count: the coding agents use those.
pub fn owner_is_here(settings: &Settings) -> Res<bool> {
    let seen = Command::new("loginctl")
        .args(["show-seat", "seat0"])
        .args(["--property=IdleHint", "--property=IdleSinceHint"])
        .output()?;
    let text = String::from_utf8(seen.stdout)?;
    if !seen.status.success() {
        return Ok(false);
    }
    if text.contains("IdleHint=no") {
        return Ok(true);
    }
    let left = text.lines().find_map(|l| l.strip_prefix("IdleSinceHint="));
    let left_ms = left.and_then(|t| t.parse::<u64>().ok()).unwrap_or(0) / 1000;
    let away = now_ms(1).saturating_sub(left_ms) * settings.num("time_scale")?.max(1);
    Ok(away < settings.num("owner_gone_after_minutes")? * 60 * 1000)
}
