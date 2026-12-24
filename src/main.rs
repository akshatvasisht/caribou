#![deny(clippy::expect_used, clippy::panic, clippy::unwrap_used)]

mod access;
mod code;
mod coordinator;
mod database;
mod folder;
mod machine;
mod progress;
mod runner;
mod service;
mod wire;
mod worker;

use serde_json::{Value, json};
use std::ffi::OsString;
use std::io::Write;
use wire::{NOT_THE_COMMAND, Res, Settings, call};

const USAGE: &str = "usage:
  caribou run [--cores N] [--ram-mb N] [--vram-mb N] [--out PATH] [--resume PATH] [--on MACHINE]
            -- COMMAND [ARGS...]
                             runs it, shows its output, exits with its code, brings back each --out
                             --resume: what the command saves as it runs and can continue from. If its
                             machine is lost, the next one gets the last whole save
                             exit code 125: the command did not run to its own end, for the reason
                             shown, such as too little memory, a failed setup or a cancel
  caribou attach JOB           follows a job again; stopping run or attach does not stop the job
  caribou submit ...           like run, but only prints the job number
  caribou status [JOB] [--json]
  caribou cancel JOB
  caribou forget MACHINE       takes a machine that is gone out of the pool; its worker can join again
  caribou coordinator          starts it in the background, and restarts it if it dies or hangs
  caribou worker NAME          the same, on each machine that runs jobs";

const NEEDS: [(&str, &str); 3] = [
    ("--cores", "cores"),
    ("--ram-mb", "ram_mb"),
    ("--vram-mb", "vram_mb"),
];

fn job_id(text: Option<&String>) -> Res<u64> {
    text.and_then(|t| t.parse().ok())
        .ok_or("expected a job number".into())
}

/// Asks again until there is an answer, so the request must be safe to repeat.
fn insist(settings: &Settings, request: &Value) -> Res<Value> {
    let mut told = false;
    loop {
        match call(settings, request) {
            Err(e) if e.is::<std::io::Error>() => {
                wire::say_once(&mut told, &format!("no answer yet, still trying: {e}"));
                std::thread::sleep(settings.pause());
            }
            done => return done,
        }
    }
}

/// The key makes a repeated request the same job, so it cannot run twice.
fn submit(settings: &Settings, args: &[String]) -> Res<(Value, Value)> {
    let split = args.iter().position(|a| a == "--").ok_or(USAGE)?;
    let mut needs = json!({});
    let (mut out, mut resume) = (Vec::new(), Vec::new());
    let mut machine = Value::Null;
    for pair in args[..split].chunks(2) {
        match pair {
            [flag, path] if flag == "--out" => out.push(path.clone()),
            [flag, path] if flag == "--resume" => resume.push(path.clone()),
            [flag, name] if flag == "--on" => machine = name.as_str().into(),
            [flag, n] => match NEEDS.iter().find(|(f, _)| f == flag) {
                Some((_, kind)) => needs[kind] = n.parse::<u64>()?.into(),
                None => return Err(USAGE.into()),
            },
            _ => return Err(USAGE.into()),
        }
    }
    let here = std::env::current_dir()?;
    let project = code::project(&here);
    let key = std::fs::read_to_string("/proc/sys/kernel/random/uuid")?;
    let source = code::snapshot(settings, &here, &out, &resume)?;
    if source.is_null() {
        eprintln!("caribou: this folder is not in Git, so the command starts in an empty one");
    }
    let request = json!({"do": "submit", "command": args[split + 1..], "needs": needs,
        "submitter": std::env::var("T3CODE_THREAD_ID").unwrap_or(project.clone()),
        "project": project, "source": source, "on": machine, "request": key.trim()});
    let job = insist(settings, &request)?["job"].clone();
    Ok((job, request["request"].clone()))
}

fn bring_back(settings: &Settings, job: &Value) -> Res<()> {
    let Some(commit) = job["result"].as_str().filter(|_| job["delivered"] == false) else {
        return Ok(());
    };
    let mut top = std::path::PathBuf::from(text(&job["source"]["top"]));
    if !top.exists() {
        let here = std::env::current_dir()?;
        if job["project"] != code::project(&here) {
            return Err(format!(
                "{} is gone; attach from another folder of the project to get the results",
                top.display()
            )
            .into());
        }
        top = code::top(&here)?;
    }
    let named = job["source"]["out"].as_array().into_iter().flatten();
    let named: Vec<&str> = named.filter_map(Value::as_str).collect();
    let brought = code::bring_back(settings, &top, commit, &named)?;
    insist(settings, &json!({"do": "delivered", "job": job["job"]}))?;
    for path in brought {
        eprintln!("caribou: brought back {}", top.join(path).display());
    }
    Ok(())
}

fn attach(settings: &Settings, job: &Value, key: Value) -> Res<i32> {
    let mut seen = json!({"do": "news", "job": job, "key": key});
    loop {
        let news = insist(settings, &seen)?;
        if news["nothing"] == true {
            continue;
        }
        if seen["attempt"].is_u64() && news["attempt"] != seen["attempt"] {
            eprintln!(
                "caribou: the last attempt ended early ({}), so it starts again",
                text(&news["last_attempt"])
            );
        }
        if news["state"] != seen["state"] && news["closed"] == false {
            eprintln!("caribou: job {job} {}", text(&news["state"]));
        }
        let mut shown = std::io::stdout().lock();
        shown.write_all(&wire::text_to_bytes(news["text"].as_str().unwrap_or("")))?;
        shown.flush()?;
        for key in ["key", "attempt", "at", "state"] {
            seen[key] = news[key].clone();
        }
        if news["closed"] == true && news["text"] == "" {
            bring_back(settings, &news)?;
            let state = text(&news["state"]);
            if state != "completed" {
                eprintln!("caribou: job {job} {state}");
            }
            return Ok(match (state.as_str(), news["exit"].as_i64()) {
                ("completed" | "failed", Some(code)) => code as i32,
                _ => NOT_THE_COMMAND,
            });
        }
    }
}

fn status(settings: &Settings, args: &[String]) -> Res<()> {
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let (json, args): (Vec<_>, Vec<_>) = args.iter().partition(|a| *a == "--json");
    let job = match args[..] {
        [] => Value::Null,
        [job] => job_id(Some(job))?.into(),
        _ => return Err(USAGE.into()),
    };
    let reply = call(settings, &json!({"do": "status", "job": job}))?;
    let jobs = reply["jobs"].as_array().ok_or("bad reply")?;
    if !job.is_null() && jobs.is_empty() {
        return Err("no such job".into());
    }
    if !json.is_empty() {
        writeln!(out, "{reply}")?;
        return Ok(());
    }
    if job.is_null() {
        for node in reply["nodes"].as_array().into_iter().flatten() {
            let heard = match node["heard_seconds_ago"].as_u64() {
                Some(s) => format!("heard {s}s ago"),
                None => "not heard since the coordinator started".into(),
            };
            let load = match &node["load"] {
                Value::Null => String::new(),
                load => format!(
                    ", {}% busy, {} MB of memory and {} MB of disk free",
                    load["busy_percent"], load["ram_free_mb"], load["disk_free_mb"]
                ),
            };
            writeln!(
                out,
                "machine {:<12} {:<10} {heard}{load}{}",
                text(&node["name"]),
                text(&node["mode"]),
                if node["resting"] == true {
                    ", avoided: the last jobs could not run there"
                } else {
                    ""
                }
            )?;
        }
    }
    for j in jobs {
        let words: Vec<String> = j["command"]
            .as_array()
            .into_iter()
            .flatten()
            .map(text)
            .collect();
        writeln!(
            out,
            "job {:<5} {:<24} {}",
            j["job"].to_string(),
            text(&j["state"]),
            words.join(" ")
        )?;
        if !job.is_null() {
            for key in [
                "submitter",
                "project",
                "machine",
                "attempt",
                "fails",
                "exit",
                "last_attempt",
                "run_ms",
                "peak_mb",
                "output",
                "tail",
            ] {
                if !j[key].is_null() {
                    writeln!(out, "  {key}: {}", text(&j[key]).trim_end())?;
                }
            }
        }
    }
    for note in reply["notes"].as_array().into_iter().flatten() {
        writeln!(out, "{}", text(note))?;
    }
    Ok(out.flush()?)
}

fn text(v: &Value) -> String {
    v.as_str().map_or_else(|| v.to_string(), String::from)
}

fn main() {
    let args = std::env::args_os().skip(1).map(OsString::into_string);
    let Ok(args) = args.collect::<Result<Vec<String>, _>>() else {
        eprintln!("caribou: an argument is not valid text");
        std::process::exit(NOT_THE_COMMAND);
    };
    if matches!(
        args.first().map(String::as_str),
        None | Some("help" | "--help")
    ) {
        println!("{USAGE}");
        return;
    }
    let result = Settings::load().and_then(|settings| match args.first().map(String::as_str) {
        Some("run") => {
            let (job, key) = submit(&settings, &args[1..])?;
            eprintln!("caribou: job {job}, to follow it again: caribou attach {job}");
            attach(&settings, &job, key)
        }
        Some("attach") => attach(&settings, &job_id(args.get(1))?.into(), Value::Null),
        Some("submit") => {
            println!("job {}", submit(&settings, &args[1..])?.0);
            Ok(0)
        }
        Some("git") => code::connect(&settings, args.get(1).map_or("", String::as_str)).map(|_| 0),
        Some("job") => match &args[1..] {
            [order, report] => runner::run(&settings, order.as_ref(), report.as_ref()).map(|_| 0),
            _ => Err(USAGE.into()),
        },
        Some("status") => status(&settings, &args[1..]).map(|_| 0),
        Some("cancel") => {
            let id = job_id(args.get(1))?;
            let done = call(&settings, &json!({"do": "cancel", "job": id}))?["cancelled"] == true;
            println!(
                "{}",
                if done {
                    "cancelled; its machine is told to stop it"
                } else {
                    "nothing to cancel"
                }
            );
            Ok(0)
        }
        Some("forget") => {
            let machine = args.get(1).ok_or(USAGE)?;
            call(&settings, &json!({"do": "forget", "machine": machine}))?;
            println!("forgotten; it comes back if its worker runs");
            Ok(0)
        }
        Some("coordinator") if args.get(1).is_some_and(|a| a == "here") => {
            coordinator::run(&settings).map(|_| 0)
        }
        Some("coordinator") => coordinator::start(&settings).map(|_| 0),
        Some("worker") => worker::run(&settings, args.get(1).map_or("", String::as_str)).map(|_| 0),
        _ => Err(USAGE.into()),
    });
    std::process::exit(result.unwrap_or_else(|e| {
        eprintln!("caribou: {e}");
        NOT_THE_COMMAND
    }));
}
