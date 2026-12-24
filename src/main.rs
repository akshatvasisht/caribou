#![deny(clippy::expect_used, clippy::panic, clippy::unwrap_used)]

mod access;
mod code;
mod coordinator;
mod database;
mod folder;
mod kernel;
mod machine;
mod progress;
mod protocol;
mod runner;
mod service;
mod tool;
mod wire;
mod worker;

use protocol::{
    Amounts, Ask, Cancel, Delivered, Follow, Followed, Forget, Job, Machine, Needs, Status, Submit,
    Submitted,
};
use std::ffi::OsString;
use std::io::Write;
use wire::{NOT_THE_COMMAND, Res, Settings, call};

const USAGE: &str = "usage:
  caribou run [--cores N] [--ram-mb N] [--vram-mb N] [--in PATH] [--out PATH] [--resume PATH]
            [--on MACHINE] -- COMMAND [ARGS...]
                             runs it, shows its output, exits with its code, brings back each --out
                             --in: what the command reads that Git does not have. A path in the
                             project is sent. For one outside it, only machines that have it are used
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

fn job_id(text: Option<&String>) -> Res<i64> {
    text.and_then(|t| t.parse().ok())
        .ok_or("expected a job number".into())
}

/// Asks again until there is an answer, so the request must be safe to repeat.
fn insist<A: Ask>(settings: &Settings, request: &A) -> Res<A::Reply> {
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

/// Gives the job's number and its key.
fn submit(settings: &Settings, args: &[String]) -> Res<(i64, String)> {
    let split = args.iter().position(|a| a == "--").ok_or(USAGE)?;
    let mut needs = Needs::default();
    let (mut reads, mut out, mut resume) = (Vec::new(), Vec::new(), Vec::new());
    let mut machine = None;
    for pair in args[..split].chunks(2) {
        match pair {
            [flag, path] if flag == "--in" => reads.push(path.clone()),
            [flag, path] if flag == "--out" => out.push(path.clone()),
            [flag, path] if flag == "--resume" => resume.push(path.clone()),
            [flag, name] if flag == "--on" => machine = Some(name.clone()),
            [flag, n] => {
                let need = match flag.as_str() {
                    "--cores" => &mut needs.cores,
                    "--ram-mb" => &mut needs.ram_mb,
                    "--vram-mb" => &mut needs.vram_mb,
                    _ => return Err(format!("unknown option {flag}\n{USAGE}").into()),
                };
                let number = n.parse().map_err(|_| format!("{flag} {n}: not a number"))?;
                *need = Some(number);
            }
            last => return Err(format!("nothing follows {}\n{USAGE}", last.join(" ")).into()),
        }
    }
    let here = std::env::current_dir()?;
    let project = code::project(&here);
    let key = std::fs::read_to_string("/proc/sys/kernel/random/uuid")?;
    let (source, paths) = code::snapshot(settings, &here, &reads, &out, &resume)?;
    needs.paths = paths;
    if source.is_none() {
        eprintln!("caribou: this folder is not in Git, so the command starts in an empty one");
    }
    let request = Submit {
        request: key.trim().into(),
        command: args[split + 1..].to_vec(),
        needs,
        submitter: std::env::var("T3CODE_THREAD_ID").unwrap_or(project.clone()),
        project,
        source,
        on: machine,
    };
    let Submitted { job } = insist(settings, &request)?;
    Ok((job, request.request))
}

fn bring_back(settings: &Settings, job: &Job) -> Res<()> {
    let (Some(commit), Some(source)) = (&job.result, &job.source) else {
        return Ok(());
    };
    if job.delivered {
        eprintln!("caribou: the results were brought back before");
        return Ok(());
    }
    let mut top = source.top.clone();
    if !top.exists() {
        let here = std::env::current_dir()?;
        if job.project != code::project(&here) {
            return Err(format!(
                "{} is gone; attach from another folder of the project to get the results",
                top.display()
            )
            .into());
        }
        top = code::top(&here)?;
    }
    let brought = code::bring_back(settings, &top, commit, source)?;
    insist(settings, &Delivered { job: job.job })?;
    for path in brought {
        eprintln!("caribou: brought back {}", top.join(path).display());
    }
    Ok(())
}

fn attach(settings: &Settings, id: i64, key: Option<String>) -> Res<i32> {
    let mut seen = Follow {
        job: id,
        key,
        attempt: None,
        at: 0,
        state: None,
    };
    loop {
        let Some(Followed { job, at, text }) = insist(settings, &seen)? else {
            continue;
        };
        if seen.attempt.is_some() && job.attempt != seen.attempt {
            eprintln!(
                "caribou: the last attempt ended early ({}), so it starts again",
                job.last_attempt.as_deref().unwrap_or("unknown")
            );
        }
        if seen.state.as_ref() != Some(&job.state) && !job.closed {
            eprintln!("caribou: job {id} {}", job.state);
        }
        let mut shown = std::io::stdout().lock();
        shown.write_all(&wire::text_to_bytes(&text))?;
        shown.flush()?;
        if job.closed && text.is_empty() {
            bring_back(settings, &job)?;
            if job.state != "completed" {
                eprintln!("caribou: job {id} {}", job.state);
            }
            return Ok(match (job.state.as_str(), job.exit) {
                ("completed" | "failed", Some(code)) => code as i32,
                _ => NOT_THE_COMMAND,
            });
        }
        seen = Follow {
            job: id,
            key: Some(job.key),
            attempt: job.attempt,
            at,
            state: Some(job.state),
        };
    }
}

fn show_machine(out: &mut impl Write, machine: &Machine) -> Res<()> {
    let heard = match machine.heard_seconds_ago {
        Some(s) => format!("heard {s}s ago"),
        None => "not heard since the coordinator started".into(),
    };
    let load = machine.load.as_ref().map_or(String::new(), |load| {
        format!(
            ", {}% busy, {} MB of memory left for jobs, {} MB of disk free",
            load.busy_percent, load.ram_for_jobs_mb, load.disk_free_mb
        )
    });
    let avoided = if machine.resting {
        ", avoided: the last jobs could not run there"
    } else {
        ""
    };
    let Amounts { cores, ram_mb, .. } = machine.lends;
    Ok(writeln!(
        out,
        "machine {:<12} {:<10} lends {cores} cores and {ram_mb} MB, {heard}{load}{avoided}",
        machine.name, machine.mode
    )?)
}

fn show_details(out: &mut impl Write, job: &Job) -> Res<()> {
    let number = |n: Option<i64>| n.map(|n| n.to_string());
    let output = job.output.as_ref().map(|path| path.display().to_string());
    for (name, value) in [
        ("submitter", Some(job.submitter.clone())),
        ("project", Some(job.project.clone())),
        ("machine", job.machine.clone()),
        ("attempt", number(job.attempt)),
        ("fails", Some(job.fails.to_string())),
        ("exit", number(job.exit)),
        ("last_attempt", job.last_attempt.clone()),
        ("run_ms", number(job.run_ms)),
        ("peak_mb", number(job.peak_mb)),
        ("output", output),
        ("tail", job.tail.clone()),
    ] {
        if let Some(value) = value {
            writeln!(out, "  {name}: {}", value.trim_end())?;
        }
    }
    Ok(())
}

fn status(settings: &Settings, args: &[String]) -> Res<()> {
    let (json, args): (Vec<_>, Vec<_>) = args.iter().partition(|a| *a == "--json");
    let job = match args[..] {
        [] => None,
        [job] => Some(job_id(Some(job))?),
        _ => return Err(USAGE.into()),
    };
    let shown = call(settings, &Status { job })?;
    if job.is_some() && shown.jobs.is_empty() {
        return Err("no such job".into());
    }
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    if !json.is_empty() {
        writeln!(out, "{}", serde_json::to_string(&shown)?)?;
        return Ok(out.flush()?);
    }
    if job.is_none() {
        for machine in &shown.nodes {
            show_machine(&mut out, machine)?;
        }
        if shown.nodes.is_empty() {
            writeln!(
                out,
                "no machine has joined yet: run caribou worker NAME on each"
            )?;
        }
    }
    for one in &shown.jobs {
        let command = one.command.join(" ");
        let time = one.placed_seconds_ago.map_or(String::new(), |s| {
            format!(" for {}h {}m", s / 3600, s / 60 % 60)
        });
        let state = one.state.clone() + &time;
        writeln!(out, "job {:<5} {state:<24} {command}", one.job)?;
        if job.is_some() {
            show_details(&mut out, one)?;
        }
    }
    for note in &shown.notes {
        writeln!(out, "{note}")?;
    }
    Ok(out.flush()?)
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
            attach(&settings, job, Some(key))
        }
        Some("attach") => attach(&settings, job_id(args.get(1))?, None),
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
            let job = job_id(args.get(1))?;
            let done = call(&settings, &Cancel { job })?.cancelled;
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
            let machine = args.get(1).ok_or(USAGE)?.clone();
            call(&settings, &Forget { machine })?;
            println!("forgotten; it comes back if its worker runs");
            Ok(0)
        }
        Some("coordinator") if args.get(1).is_some_and(|a| a == "here") => {
            coordinator::run(&settings).map(|_| 0)
        }
        Some("coordinator") => coordinator::start(&settings).map(|_| 0),
        Some("goodbye") => {
            worker::goodbye(&settings, args.get(1).map_or("", String::as_str)).map(|_| 0)
        }
        Some("worker") => worker::run(&settings, args.get(1).map_or("", String::as_str)).map(|_| 0),
        _ => Err(USAGE.into()),
    });
    std::process::exit(result.unwrap_or_else(|e| {
        eprintln!("caribou: {e}");
        NOT_THE_COMMAND
    }));
}
