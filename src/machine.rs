use crate::tool::{QUICK, ask, output};
use crate::wire::{MB, MINUTE_MS, Res, Settings, now_ms};
use std::path::Path;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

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

/// How often the machine could sort some numbers in a second. The best try counts, as other programs run too.
pub fn speed() -> u64 {
    let tries = (0..20).map(|_| {
        let scattered = |n: u64| n.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut numbers: Vec<u64> = (0..50_000).map(scattered).collect();
        let begun = Instant::now();
        numbers.sort_unstable();
        std::hint::black_box(numbers);
        begun.elapsed()
    });
    let best = tries.min().unwrap_or_default();
    1_000_000 / best.as_micros().max(1) as u64
}

pub fn disk_free_mb(folder: &Path) -> Res<u64> {
    let args = ["--output=avail", "--block-size=1M", "--"];
    let folder = folder.to_str().ok_or("a folder's name is not valid text")?;
    let text = ask("df", &[&args[..], &[folder]].concat(), QUICK)?.ok_or("df is missing")?;
    Ok(text.lines().last().unwrap_or("").trim().parse()?)
}

/// An empty folder does not count: it may be where a disk belongs that is not mounted.
pub fn can_read(path: &str) -> bool {
    let args = "-maxdepth 0 -readable ( -not -type d -o -not -empty )".split(' ');
    let args: Vec<&str> = ["-L", path].into_iter().chain(args).collect();
    let looked = output("find", &args, QUICK);
    matches!(looked, Ok(Some(out)) if !out.stdout.is_empty())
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
    let args = [
        "show-seat",
        "seat0",
        "--property=IdleHint",
        "--property=IdleSinceHint",
    ];
    let seen = output("loginctl", &args, QUICK)?.ok_or("loginctl is missing")?;
    if !seen.status.success() {
        return Ok(false);
    }
    let text = String::from_utf8(seen.stdout)?;
    if text.contains("IdleHint=no") {
        return Ok(true);
    }
    let left = text.lines().find_map(|l| l.strip_prefix("IdleSinceHint="));
    let left_ms = left.and_then(|t| t.parse::<u64>().ok()).unwrap_or(0) / 1000;
    let away = now_ms(1).saturating_sub(left_ms) * settings.time_scale.get();
    Ok(away < settings.owner_gone_after_minutes * MINUTE_MS)
}
