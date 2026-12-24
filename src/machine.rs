use crate::wire::{MB, MINUTE_MS, Res, Settings, now_ms};
use std::io::ErrorKind;
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const ASK_AGAIN: Duration = Duration::from_millis(100);
/// A broken driver can leave its own tools waiting for ever.
const GPU_ANSWERS_IN: Duration = Duration::from_secs(20);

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
    let args = ["--query-gpu=memory.total", "--format=csv,noheader,nounits"];
    match ask("nvidia-smi", &args, GPU_ANSWERS_IN) {
        Ok(text) => sizes.extend(
            text.unwrap_or_default()
                .lines()
                .filter_map(|l| l.trim().parse::<u64>().ok()),
        ),
        Err(e) => println!("{e}, so NVIDIA cards are not used"),
    }
    if let Ok(cards) = std::fs::read_dir("/sys/class/drm") {
        for card in cards.flatten() {
            if let Ok(bytes) =
                std::fs::read_to_string(card.path().join("device/mem_info_vram_total"))
            {
                sizes.push(bytes.trim().parse::<u64>()? / MB);
            }
        }
    }
    Ok(sizes.into_iter().max().unwrap_or(0))
}

/// What a tool prints, or nothing if this machine does not have it. The answer must be short.
fn ask(tool: &str, args: &[&str], limit: Duration) -> Res<Option<String>> {
    let asked = Command::new(tool)
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn();
    let mut asked = match asked {
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
        asked => asked?,
    };
    let begun = Instant::now();
    while begun.elapsed() < limit {
        if asked.try_wait()?.is_none() {
            std::thread::sleep(ASK_AGAIN);
            continue;
        }
        let out = asked.wait_with_output()?;
        if !out.status.success() {
            return Err(format!("{tool} failed").into());
        }
        return Ok(Some(String::from_utf8(out.stdout)?));
    }
    let _ = asked.kill();
    Err(format!("{tool} does not answer").into())
}

pub fn gpu_answers() -> bool {
    ask("nvidia-smi", &["--list-gpus"], GPU_ANSWERS_IN).is_ok()
}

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
    let away = now_ms(1).saturating_sub(left_ms) * settings.time_scale.get();
    Ok(away < settings.owner_gone_after_minutes * MINUTE_MS)
}

#[cfg(test)]
mod tests {
    use super::{ASK_AGAIN, Res, ask};

    #[test]
    fn a_tool_may_be_missing_fail_or_hang() -> Res<()> {
        assert_eq!(ask("no-such-tool", &[], ASK_AGAIN)?, None);
        assert_eq!(ask("echo", &["8"], ASK_AGAIN * 50)?, Some("8\n".into()));
        assert!(ask("false", &[], ASK_AGAIN * 50).is_err());
        assert!(ask("sleep", &["60"], ASK_AGAIN).is_err());
        Ok(())
    }
}
