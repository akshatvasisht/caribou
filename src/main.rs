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

use code::Brought;
use protocol::{
    Amounts, Cancel, Delivered, Follow, Followed, Forget, Job, Machine, Needs, PART, Status,
    Submit, Submitted, fill_in,
};
use std::ffi::OsString;
use std::io::Write;
use std::num::NonZeroU32;
use wire::{NOT_THE_COMMAND, Res, Settings, call, insist};

const USAGE: &str = "usage:
  caribou run [--cores N] [--ram-mb N] [--vram-mb N] [--in PATH] [--out PATH] [--resume PATH]
            [--on MACHINE] [--parts N] -- COMMAND [ARGS...]
                             runs it, shows its output, exits with its code, brings back each --out
                             --in: what the command reads that Git does not have. A path in the
                             project is sent. For one outside it, only machines that have it are used
                             --resume: what the command saves as it runs and can continue from. If its
                             machine is lost, the next one gets the last whole save
                             --parts: runs it N times, each where it fits best. {part} in COMMAND,
                             --out and --resume becomes 1 to N. The exit code is the worst one
                             exit code 125: the command did not run to its own end or what it made at
                             --out is not here, for the reason shown, such as too little memory, a
                             failed setup or a cancel
  caribou attach JOB           follows a job again; stopping run or attach does not stop the job
  caribou submit ...           like run, but only prints the job number
  caribou status [JOB] [--json]
  caribou cancel JOB...
  caribou forget MACHINE       takes a machine that is gone out of the pool; its worker can join again
  caribou coordinator          starts it in the background, and restarts it if it dies or hangs
  caribou worker NAME          the same, on each machine that runs jobs";

fn job_id(text: Option<&String>) -> Res<i64> {
    text.and_then(|t| t.parse().ok())
        .ok_or("expected a job number".into())
}

/// The number of each job, and the key that proves it is the one that was sent.
fn submit(settings: &Settings, args: &[String]) -> Res<Vec<(i64, String)>> {
    let split = args.iter().position(|a| a == "--").ok_or(USAGE)?;
    let mut needs = Needs::default();
    let (mut reads, mut out, mut resume) = (Vec::new(), Vec::new(), Vec::new());
    let (mut machine, mut parts) = (None, None);
    for pair in args[..split].chunks(2) {
        match pair {
            [flag, path] if flag == "--in" => reads.push(path.clone()),
            [flag, path] if flag == "--out" => out.push(path.clone()),
            [flag, path] if flag == "--resume" => resume.push(path.clone()),
            [flag, name] if flag == "--on" => machine = Some(name.clone()),
            [flag, n] if flag == "--parts" => {
                let number: Result<NonZeroU32, _> = n.parse();
                parts = Some(number.map_err(|_| format!("--parts {n}: not a number above 0"))?);
            }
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
    let command = args[split + 1..].to_vec();
    if parts.is_some() && !command.iter().any(|word| word.contains(PART)) {
        return Err(
            format!("--parts needs {PART} in the command, or each part does it all").into(),
        );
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
        command,
        part: None,
        needs,
        submitter: std::env::var("T3CODE_THREAD_ID").unwrap_or(project.clone()),
        project,
        source,
        on: machine,
    };
    let send = |part: Option<u32>| {
        let mut request = request.clone();
        if let Some(part) = part {
            request.request += &format!("-{part}");
        }
        if let Some(source) = &mut request.source {
            for path in source.out.iter_mut().chain(&mut source.resume) {
                *path = fill_in(path, part);
            }
        }
        request.part = part;
        let Submitted { job } = insist(settings, || call(settings, &request))?;
        Ok((job, request.request))
    };
    match parts {
        Some(parts) => (1..=parts.get()).map(|part| send(Some(part))).collect(),
        None => Ok(vec![send(None)?]),
    }
}

fn bring_back(settings: &Settings, job: &Job, before: &mut Brought) -> Res<()> {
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
    let brought = code::bring_back(settings, &top, commit, source, before)?;
    insist(settings, || call(settings, &Delivered { job: job.job }))?;
    for path in brought {
        eprintln!("caribou: brought back {}", top.join(path).display());
    }
    Ok(())
}

/// An agent's tools may keep only the start of a long output, so the first line says how to see the end.
fn run(settings: &Settings, args: &[String]) -> Res<i32> {
    let jobs = submit(settings, args)?;
    for (job, _) in &jobs {
        eprintln!(
            "caribou: job {job}. Its last lines: caribou status {job}. To follow it again: caribou attach {job}"
        );
    }
    let (mut before, mut worst) = (Brought::new(), 0);
    let several = jobs.len() > 1;
    for (job, key) in jobs {
        if several {
            eprintln!("caribou: output of job {job}");
        }
        let code = attach(settings, job, Some(key), &mut before).unwrap_or_else(|e| {
            eprintln!("caribou: {e}");
            NOT_THE_COMMAND
        });
        worst = std::cmp::max_by_key(worst, code, |code| (*code == NOT_THE_COMMAND, *code));
    }
    Ok(worst)
}

/// The last line, so that `2>&1 | tail` still shows what the exit code was.
fn show_end(job: &Job) {
    let end = match job.attempts.last() {
        Some(last) if last.how == job.state => last.to_string(),
        Some(last) => format!("{}, last attempt: {last}", job.state),
        None => job.state.clone(),
    };
    eprintln!("caribou: job {} {end}", job.job);
}

fn attach(settings: &Settings, id: i64, key: Option<String>, before: &mut Brought) -> Res<i32> {
    let mut seen = Follow {
        job: id,
        key,
        attempt: None,
        at: 0,
        state: None,
    };
    let (mut told, mut unfinished) = (0, false);
    loop {
        let Some(Followed { job, at, text }) = insist(settings, || call(settings, &seen))? else {
            continue;
        };
        if unfinished && (text.is_empty() || job.attempt != seen.attempt) {
            eprintln!();
        }
        unfinished = !text.is_empty() && !text.ends_with('\n');
        let earlier = job.attempts.len().saturating_sub(job.closed.into());
        for ended in job.attempts.iter().take(earlier).skip(told) {
            let (attempt, machine) = (ended.attempt, &ended.machine);
            eprintln!("caribou: attempt {attempt} on {machine}: {ended}");
        }
        told = earlier;
        if seen.state.as_ref() != Some(&job.state) && !job.closed {
            eprintln!("caribou: job {id} {}", job.state);
        }
        let mut shown = std::io::stdout().lock();
        shown.write_all(&wire::text_to_bytes(&text))?;
        shown.flush()?;
        if job.closed && text.is_empty() {
            let exit = job.attempts.last().and_then(|last| last.exit);
            let code = exit.map_or(NOT_THE_COMMAND, |code| code as i32);
            match bring_back(settings, &job, before) {
                Err(e) if code != 0 => eprintln!("caribou: {e}"),
                brought => brought?,
            }
            show_end(&job);
            return Ok(code);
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

fn cancel(settings: &Settings, job: i64) -> Res<()> {
    let done = call(settings, &Cancel { job })?.cancelled;
    println!(
        "job {job}: {}",
        if done {
            "cancelled; its machine is told to stop it"
        } else {
            "nothing to cancel"
        }
    );
    Ok(())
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
    writeln!(out, "  submitter: {}", job.submitter)?;
    writeln!(out, "  project: {}", job.project)?;
    for ended in &job.attempts {
        let (attempt, machine) = (ended.attempt, &ended.machine);
        let peak = ended.peak_mb.map(|mb| format!(", peak {mb} MB"));
        let peak = peak.unwrap_or_default();
        writeln!(out, "  attempt {attempt} on {machine}: {ended}{peak}")?;
    }
    if let Some(output) = &job.output {
        writeln!(out, "  output: {}", output.display())?;
    }
    if let Some(tail) = &job.tail {
        writeln!(out, "  tail: {}", tail.trim_end())?;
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
        let command = match command.split_once('\n') {
            Some((first, _)) if job.is_none() => format!("{first} ..."),
            _ => command,
        };
        let time = one.placed_seconds_ago.map_or(String::new(), |s| {
            format!(" for {}h {}m", s / 3600, s / 60 % 60)
        });
        let state = one.state.clone() + &time;
        writeln!(out, "job {:<5} {state:<24}  {command}", one.job)?;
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
        Some("run") => run(&settings, &args[1..]),
        Some("attach") => attach(&settings, job_id(args.get(1))?, None, &mut Brought::new()),
        Some("submit") => {
            for (job, _) in submit(&settings, &args[1..])? {
                println!("job {job}");
            }
            Ok(0)
        }
        Some("git") => code::connect(&settings, args.get(1).map_or("", String::as_str)).map(|_| 0),
        Some("job") => match &args[1..] {
            [order, report] => runner::run(&settings, order.as_ref(), report.as_ref()).map(|_| 0),
            _ => Err(USAGE.into()),
        },
        Some("status") => status(&settings, &args[1..]).map(|_| 0),
        Some("cancel") => {
            let jobs = args[1..].iter().map(|job| job_id(Some(job)));
            let jobs = jobs.collect::<Res<Vec<i64>>>()?;
            if jobs.is_empty() {
                return Err(USAGE.into());
            }
            for job in jobs {
                cancel(&settings, job)?;
            }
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
