#![deny(clippy::unwrap_used)]

mod coordinator;
mod wire;
mod worker;

use serde_json::{Value, json};
use wire::{Res, Settings, call};

const USAGE: &str = "usage:
  pool submit [--cores N] [--ram-mb N] [--vram-mb N] [--request KEY] -- COMMAND [ARGS...]
  pool status [JOB]
  pool cancel JOB
  pool coordinator
  pool worker NAME          starts it in the background, and restarts it if it dies or hangs";

const NEEDS: [(&str, &str); 3] = [
    ("--cores", "cores"),
    ("--ram-mb", "ram_mb"),
    ("--vram-mb", "vram_mb"),
];

fn job_id(text: Option<&String>) -> Res<u64> {
    text.and_then(|t| t.parse().ok())
        .ok_or("expected a job number".into())
}

/// The main Git folder, which every worktree of a project shares.
fn project() -> Res<String> {
    let git = std::process::Command::new("git")
        .args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
        .output();
    let folder = match git {
        Ok(out) if out.status.success() => String::from_utf8(out.stdout)?,
        _ => std::env::current_dir()?.display().to_string(),
    };
    Ok(folder.trim_end().trim_end_matches("/.git").into())
}

fn submit(settings: &Settings, args: &[String]) -> Res<()> {
    let split = args.iter().position(|a| a == "--").ok_or(USAGE)?;
    let project = project()?;
    let mut request = json!({"do": "submit", "command": args[split + 1..],
        "submitter": std::env::var("T3CODE_THREAD_ID").unwrap_or(project.clone()), "project": project,
        "request": std::fs::read_to_string("/proc/sys/kernel/random/uuid")?.trim()});
    for (_, kind) in NEEDS {
        request["needs"][kind] = settings.num(&format!("default_job.{kind}"))?.into();
    }
    for pair in args[..split].chunks(2) {
        match pair {
            [flag, key] if flag == "--request" => request["request"] = key.as_str().into(),
            [flag, n] => match NEEDS.iter().find(|(f, _)| f == flag) {
                Some((_, kind)) => request["needs"][kind] = n.parse::<u64>()?.into(),
                None => return Err(USAGE.into()),
            },
            _ => return Err(USAGE.into()),
        }
    }
    let reply = call(settings, &request).map_err(|e| {
        if e.is::<std::io::Error>() {
            format!(
                "no answer ({e}), so the job may or may not be queued.\n\
                     Repeat the command with --request {} and it cannot run twice",
                text(&request["request"])
            )
            .into()
        } else {
            e
        }
    })?;
    println!("job {}", reply["job"]);
    Ok(())
}

fn status(settings: &Settings, args: &[String]) -> Res<()> {
    let job = if args.is_empty() {
        Value::Null
    } else {
        job_id(args.first())?.into()
    };
    let reply = call(settings, &json!({"do": "status", "job": job}))?;
    let jobs = reply["jobs"].as_array().ok_or("bad reply")?;
    if !job.is_null() && jobs.is_empty() {
        return Err("no such job".into());
    }
    if job.is_null() {
        for node in reply["nodes"].as_array().into_iter().flatten() {
            let heard = match node["heard_seconds_ago"].as_u64() {
                Some(s) => format!("heard {s}s ago"),
                None => "not heard since the coordinator started".into(),
            };
            println!(
                "machine {:<12} {:<10} {heard}",
                text(&node["name"]),
                text(&node["mode"])
            );
        }
    }
    for j in jobs {
        let words: Vec<String> = j["command"]
            .as_array()
            .into_iter()
            .flatten()
            .map(text)
            .collect();
        println!(
            "job {:<5} {:<24} {}",
            j["job"].to_string(),
            text(&j["state"]),
            words.join(" ")
        );
        if !job.is_null() {
            for key in [
                "submitter",
                "project",
                "machine",
                "attempt",
                "fails",
                "exit",
                "output",
                "tail",
            ] {
                if !j[key].is_null() {
                    println!("  {key}: {}", text(&j[key]).trim_end());
                }
            }
        }
    }
    Ok(())
}

fn text(v: &Value) -> String {
    v.as_str().map_or_else(|| v.to_string(), String::from)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = Settings::load().and_then(|settings| match args.first().map(String::as_str) {
        Some("submit") => submit(&settings, &args[1..]),
        Some("status") => status(&settings, &args[1..]),
        Some("cancel") => {
            let id = job_id(args.get(1))?;
            let done = call(&settings, &json!({"do": "cancel", "job": id}))?["cancelled"] == true;
            println!(
                "{}",
                if done {
                    "cancelled; it stops at the machine's next heartbeat"
                } else {
                    "nothing to cancel"
                }
            );
            Ok(())
        }
        Some("coordinator") => coordinator::run(&settings),
        Some("worker") => worker::run(&settings, args.get(1).map_or("", String::as_str)),
        _ => Err(USAGE.into()),
    });
    if let Err(e) = result {
        eprintln!("{e}");
        std::process::exit(1);
    }
}
