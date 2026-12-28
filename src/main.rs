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

use clap::{Args, Parser};
use code::Brought;
use protocol::{
    Cancel, Delivered, Drain, Follow, Followed, Forget, Job, Machine, Needs, PART, Status, Submit,
    fill_in,
};
use std::io::Write;
use std::num::NonZeroU32;
use std::path::PathBuf;
use std::sync::LazyLock;
use wire::{NOT_THE_COMMAND, Res, Settings, call, insist, say};

const EXIT_CODES: &str = "Example: caribou run --out dist -- npm run build

Exit code 125: the command did not run to its own end or what it made at --out is not here, for the reason shown,
such as too little memory, a failed setup, a cancel or a mistake in these arguments";

static VERSION: LazyLock<String> = LazyLock::new(|| {
    format!(
        "{} protocol {:08x}",
        env!("CARGO_PKG_VERSION"),
        wire::version()
    )
});

/// Runs commands on whichever of your machines suits them best
#[derive(Parser)]
#[command(name = "caribou", version = VERSION.as_str(), after_help = EXIT_CODES)]
enum Do {
    /// Runs a command, shows its output, exits with its code
    #[command(after_help = EXIT_CODES)]
    Run(Work),
    /// Like run, but only prints the job's number and does not wait
    Submit(Work),
    /// Follows a job again. Stopping run or attach does not stop the job. Results that are gone from here come back
    Attach { job: i64 },
    /// Shows the machines and this project's jobs, or outside a project all jobs. Or one job and the end of its output
    Status {
        job: Option<i64>,
        #[arg(long)]
        json: bool,
    },
    /// Stops jobs
    Cancel {
        #[arg(required = true)]
        jobs: Vec<i64>,
    },
    /// Gives a machine no new jobs, and waits until its last one has ended. It stays so, even after a restart
    Drain { machine: String },
    /// Gives a drained machine jobs again
    Undrain { machine: String },
    /// Takes a machine that is gone out of the pool. Its worker can join again
    Forget { machine: String },
    /// Starts the coordinator in the background, and restarts it if it dies or hangs
    Coordinator {
        #[arg(hide = true, value_parser = ["here"])]
        here: Option<String>,
    },
    /// The same for a worker, on each machine that runs jobs
    Worker {
        /// The machine's own name if not given
        name: Option<String>,
    },
    #[command(hide = true)]
    Job { order: PathBuf, report: PathBuf },
    #[command(hide = true)]
    Git { service: String },
    #[command(hide = true)]
    Goodbye { name: String },
}

#[derive(Args)]
struct Work {
    /// Learned from earlier runs if not given
    #[arg(long, value_name = "N")]
    cores: Option<u64>,
    /// Memory limit. Learned as well, so set it for a new command that needs much
    #[arg(long, value_name = "N")]
    ram_mb: Option<u64>,
    /// GPU memory, which is not learned. Without it the command sees no GPU
    #[arg(long, value_name = "N")]
    vram_mb: Option<u64>,
    /// What the command reads that Git does not have. A path in the project is sent. For one outside it, only
    /// machines that have it are used
    #[arg(long = "in", value_name = "PATH")]
    reads: Vec<String>,
    /// What the command makes, to bring back. Emptied before the command runs, except for files sent with the code
    #[arg(long, value_name = "PATH")]
    out: Vec<String>,
    /// What the command saves as it runs and can continue from. If its machine is lost, the next one gets the last
    /// whole save. Write each save under another name, then rename it
    #[arg(long, value_name = "PATH")]
    resume: Vec<String>,
    /// Uses only this machine
    #[arg(long, value_name = "MACHINE")]
    on: Option<String>,
    /// Runs it N times, each where it fits best. {part} in COMMAND, --out and --resume becomes 1 to N. The exit code
    /// is the worst one
    #[arg(long, value_name = "N")]
    parts: Option<NonZeroU32>,
    /// Not run by a shell: for &&, |, > or NAME=value, use sh -c '...'
    #[arg(last = true, required = true)]
    command: Vec<String>,
}

fn submit(settings: &Settings, work: Work) -> Res<Vec<i64>> {
    let Work { command, parts, .. } = work;
    if parts.is_some() && !command.iter().any(|word| word.contains(PART)) {
        return Err(
            format!("--parts needs {PART} in the command, or each part does it all").into(),
        );
    }
    let here = std::env::current_dir()?;
    let project = code::project(&here);
    let key = std::fs::read_to_string("/proc/sys/kernel/random/uuid")?;
    let (source, paths) = code::snapshot(settings, &here, &work.reads, &work.out, &work.resume)?;
    let needs = Needs {
        cores: work.cores,
        ram_mb: work.ram_mb,
        vram_mb: work.vram_mb,
        paths,
    };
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
        source: source.map(Box::new),
        on: work.on,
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
        Ok(insist(settings, || call(settings, &request))?.job)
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
    let mut out = source.out.iter().map(|path| top.join(path));
    if job.delivered
        && let Some(here) = out.find(|path| path.exists())
    {
        eprintln!(
            "caribou: the results were brought back before; to get them again, move {} and attach again",
            here.display()
        );
        return Ok(());
    }
    let brought = code::bring_back(settings, &top, commit, source, before)?;
    insist(settings, || call(settings, &Delivered { job: job.job }))?;
    for path in brought {
        eprintln!("caribou: brought back {}", top.join(path).display());
    }
    Ok(())
}

/// An agent's tools may keep only the start of a long output, so the first line says how to see the end.
fn run(settings: &Settings, work: Work) -> Res<i32> {
    let jobs = submit(settings, work)?;
    for job in &jobs {
        eprintln!(
            "caribou: job {job}. Its last lines: caribou status {job}. To follow it again: caribou attach {job}"
        );
    }
    let (mut before, mut worst, mut failed) = (Brought::new(), 0, Vec::new());
    let all = jobs.len();
    for job in jobs {
        if all > 1 {
            eprintln!("caribou: output of job {job}");
        }
        let code = attach(settings, job, &mut before).unwrap_or_else(|e| {
            eprintln!("caribou: {e}");
            NOT_THE_COMMAND
        });
        worst = std::cmp::max_by_key(worst, code, |code| (*code == NOT_THE_COMMAND, *code));
        failed.extend((code != 0).then_some(job));
    }
    if all > 1 {
        eprintln!("caribou: {all} jobs, exit code {worst}, failed: {failed:?}");
    }
    Ok(worst)
}

/// The last line, so that `2>&1 | tail` still shows what the exit code was.
fn show_end(job: &Job) {
    let tries = job.attempts.len();
    let end = match job.attempts.last() {
        Some(last) if last.how == job.state => last.to_string(),
        Some(last) => format!("{}, last of {tries} attempts: {last}", job.state),
        None => job.state.clone(),
    };
    eprintln!("caribou: job {} {end}", job.job);
}

fn attach(settings: &Settings, id: i64, before: &mut Brought) -> Res<i32> {
    let mut seen = Follow {
        job: id,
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
        let moved = seen.state.as_ref() != Some(&job.state) || seen.attempt != job.attempt;
        if moved && !job.closed {
            eprintln!("caribou: job {id} {}", job.state);
        }
        let mut shown = std::io::stdout().lock();
        shown.write_all(&wire::text_to_bytes(&text))?;
        shown.flush()?;
        if job.closed && text.is_empty() {
            let exit = job.attempts.last().and_then(|last| last.exit);
            let code = exit.map_or(NOT_THE_COMMAND, |code| code as i32);
            let brought = bring_back(settings, &job, before);
            show_end(&job);
            let Err(e) = brought else { return Ok(code) };
            let code = if code == 0 { NOT_THE_COMMAND } else { code };
            eprintln!("caribou: exit code {code}, and the results are not here: {e}");
            return Ok(code);
        }
        seen = Follow {
            job: id,
            attempt: job.attempt,
            at,
            state: Some(job.state),
        };
    }
}

fn cancel(settings: &Settings, job: i64) -> Res<()> {
    let done = call(settings, &Cancel { job })?.cancelled;
    let how = if done {
        "cancelled; a machine that runs it is told to stop"
    } else {
        "had already ended"
    };
    say(&format!("job {job}: {how}"))
}

/// Fails if the drain was ended meanwhile, so that no script goes on to stop a machine that has jobs.
fn drain(settings: &Settings, machine: String) -> Res<()> {
    let name = machine.clone();
    call(settings, &Drain { machine, on: true })?;
    let mut told = false;
    loop {
        let shown = insist(settings, || call(settings, &code::NO_JOBS))?;
        let found = shown.nodes.iter().find(|node| node.name == name);
        match found.map(|node| node.mode.as_str()) {
            Some("draining") => wire::say_once(
                &mut told,
                "waiting for its jobs to end; stopping this command does not end the drain",
            ),
            Some("drained") | None => {
                return say(&format!(
                    "{name} is empty; to give it jobs again: caribou undrain {name}"
                ));
            }
            Some(_) => return Err(format!("someone ended the drain of {name}").into()),
        }
        std::thread::sleep(settings.pause());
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
    let lends = &machine.lends;
    Ok(writeln!(
        out,
        "machine {:<12} {:<10} lends {} cores, {} MB of memory, {} MB of GPU memory, {heard}{load}{avoided}",
        machine.name, machine.mode, lends.cores, lends.ram_mb, lends.vram_mb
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

fn status(settings: &Settings, job: Option<i64>, json: bool) -> Res<()> {
    let here = std::env::current_dir().unwrap_or_default();
    let of_project = job.is_none() && code::top(&here).is_ok();
    let project = of_project.then(|| code::project(&here));
    let shown = call(settings, &Status { job, project })?;
    if job.is_some() && shown.jobs.is_empty() {
        return Err("no such job".into());
    }
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    if json {
        writeln!(out, "{}", serde_json::to_string(&shown)?)?;
        return Ok(out.flush()?);
    }
    if job.is_none() {
        for machine in &shown.nodes {
            show_machine(&mut out, machine)?;
        }
        if shown.nodes.is_empty() {
            writeln!(out, "no machine has joined yet: run caribou worker on each")?;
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
        let results = match &one.result {
            Some(_) if !one.delivered => ", results wait for caribou attach",
            _ => "",
        };
        let state = one.state.clone() + &time + results;
        writeln!(out, "job {} {state:<24}  {command}", one.job)?;
        if job.is_some() {
            show_details(&mut out, one)?;
        }
    }
    for note in &shown.notes {
        writeln!(out, "{note}")?;
    }
    Ok(out.flush()?)
}

fn obey(what: Do) -> Res<i32> {
    let settings = &Settings::load()?;
    match what {
        Do::Run(work) => return run(settings, work),
        Do::Submit(work) => {
            for job in submit(settings, work)? {
                say(&job.to_string())?;
            }
        }
        Do::Attach { job } => return attach(settings, job, &mut Brought::new()),
        Do::Status { job, json } => status(settings, job, json)?,
        Do::Cancel { jobs } => {
            let mut code = 0;
            for job in jobs {
                if let Err(e) = cancel(settings, job) {
                    eprintln!("caribou: job {job}: {e}");
                    code = NOT_THE_COMMAND;
                }
            }
            return Ok(code);
        }
        Do::Drain { machine } => drain(settings, machine)?,
        Do::Undrain { machine } => {
            call(settings, &Drain { machine, on: false })?;
            say("it gets jobs again")?;
        }
        Do::Forget { machine } => {
            call(settings, &Forget { machine })?;
            say("forgotten; it comes back if its worker runs")?;
        }
        Do::Coordinator { here: Some(_) } => coordinator::run(settings)?,
        Do::Coordinator { here: None } => coordinator::start(settings)?,
        Do::Worker { name } => worker::run(settings, name)?,
        Do::Job { order, report } => runner::run(settings, &order, &report)?,
        Do::Git { service } => code::connect(settings, &service)?,
        Do::Goodbye { name } => worker::goodbye(settings, &name)?,
    }
    Ok(0)
}

fn main() {
    let result = match Do::try_parse() {
        Ok(what) => obey(what),
        Err(e) if !e.use_stderr() => e.print().map(|()| 0).map_err(Into::into),
        Err(e) => Err(e.to_string().trim().into()),
    };
    std::process::exit(result.unwrap_or_else(|e| {
        eprintln!("caribou: {e}");
        NOT_THE_COMMAND
    }));
}
