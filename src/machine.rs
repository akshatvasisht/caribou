use crate::tool::{QUICK, ask, output};
use crate::wire::{MB, MINUTE_MS, Res, Settings, now_ms};
use std::path::Path;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const GPU_ANSWERS_IN: Duration = Duration::from_secs(20);
const WINDOWS_ANSWERS_IN: Duration = Duration::from_secs(20);
const OWNER_POLL_MS: u64 = 5_000;
const WINDOWS_WATCHES_FOR: Duration = Duration::from_secs(600);
const WINDOWS_AWAY_MS: &str = r#"
$user = Add-Type -Name User -PassThru -MemberDefinition '
[DllImport("user32.dll")] public static extern bool GetLastInputInfo(uint[] info);
[DllImport("kernel32.dll")] public static extern uint GetTickCount();'
$info = [uint32[]](8, 0)
while ($true) {
    if (-not $user::GetLastInputInfo($info)) { exit 1 }
    $away = ([long]$user::GetTickCount() - $info[1] + 4294967296) % 4294967296
    if ($away -lt $limit -or $seconds-- -le 0) { break }
    Start-Sleep 1
}
$away"#;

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

/// `-not -empty`: an empty folder may be where a disk belongs that is not mounted.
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

pub fn is_wsl() -> Res<bool> {
    let seen = output("systemd-detect-virt", &["--container"], QUICK)?;
    Ok(seen.is_some_and(|seen| seen.stdout.trim_ascii() == b"wsl"))
}

/// Remote logins do not count: the coding agents use those.
fn linux_owner_away_ms() -> Res<u64> {
    let args = [
        "show-seat",
        "seat0",
        "--property=IdleHint",
        "--property=IdleSinceHint",
    ];
    let seen = output("loginctl", &args, QUICK)?.ok_or("loginctl is missing")?;
    let text = String::from_utf8(seen.stdout)?;
    if seen.status.success() && text.contains("IdleHint=no") {
        return Ok(0);
    }
    let left = text.lines().find_map(|l| l.strip_prefix("IdleSinceHint="));
    let left_ms = left.and_then(|t| t.parse::<u64>().ok()).unwrap_or(0) / 1000;
    Ok(now_ms(1).saturating_sub(left_ms))
}

/// Starting PowerShell costs far more than asking, so one process watches until the owner is back.
fn windows_owner_away_ms(limit_ms: u64, watch: Duration) -> Res<u64> {
    let seconds = watch.as_secs();
    let script = format!("$limit = {limit_ms}; $seconds = {seconds}\n{WINDOWS_AWAY_MS}");
    let args = ["-NoProfile", "-NonInteractive", "-Command", &script];
    let said = ask("powershell.exe", &args, watch + WINDOWS_ANSWERS_IN)?;
    let said = said.ok_or("powershell.exe is not in PATH, and yields_to_owner needs it in WSL")?;
    Ok(said.trim().parse()?)
}

pub struct Presence {
    pub here: bool,
    pub ask_again: Duration,
}

pub fn look_for_owner(settings: &Settings, wsl: bool, was_here: bool) -> Res<Presence> {
    let scale = settings.time_scale.get();
    let limit = settings.owner_gone_after_minutes * MINUTE_MS / scale;
    let (away, wait) = if wsl {
        let watch = if was_here {
            Duration::ZERO
        } else {
            WINDOWS_WATCHES_FOR
        };
        let away = windows_owner_away_ms(limit, watch)?;
        (away, limit.saturating_sub(away))
    } else {
        (linux_owner_away_ms()?, 0)
    };
    Ok(Presence {
        here: away < limit,
        ask_again: Duration::from_millis(wait.max(OWNER_POLL_MS / scale)),
    })
}
