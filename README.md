<p align="center">
  <img src="logo.svg" alt="Caribou logo" width="180">
</p>

<h1 align="center">Caribou</h1>

<p align="center">A job scheduler for your Linux machines.</p>

Caribou runs a shell command on whichever of your machines should finish it first. It is designed for coding agents and
works from any shell.

```
$ caribou run -- cargo test
caribou: job 1798182179123 placed on desktop
   Compiling caribou v0.1.0
   ...
test result: ok. 6 passed; 0 failed
caribou: job 1798182179123 completed after 10 s, exit code 0
```

- **Uses your code as it is.** Uncommitted changes are sent, and the files that you name come back.
- **Picks the fastest machine** by its speed, its load, and earlier runs of the same command.
- **Learns what a command needs,** and reserves that many cores and that much memory.
- **Recovers from failures.** If a machine is lost, its jobs run again on another one, from a checkpoint if they save one.
- **Shares fairly.** One project with many jobs does not block the others.
- **Formally verified.** Proved in Lean: the scheduler never overbooks a machine or loses a job. Model-checked in TLA+: no
  job runs on two machines at once.

## Installation

> **Security:** jobs run as your user, without a sandbox. With several machines, every user and program on your
> [Tailscale](https://tailscale.com) devices can submit jobs.

Caribou needs Linux with systemd, and Git 2.41 or newer. It is built from source with [Rust](https://rustup.rs) and
[Lean](https://lean-lang.org/install/).

### One machine

```
git clone https://github.com/akshatvasisht/caribou && cd caribou
cargo install --path .
(cd lean && lake build) && install lean/.lake/build/bin/cariboukernel ~/.cargo/bin
```

Start the coordinator and a worker, and run a job:

```
caribou coordinator
caribou worker
caribou run -- hostname
```

Both keep running in the background as systemd services.

### More machines

1. Put all machines in one Tailscale network.
2. On each, create `~/.config/caribou/settings.json` with the Tailscale address of the coordinator's machine:

   ```json
   { "listen": "100.101.102.103:7171" }
   ```

3. On that machine, stop the coordinator and the worker with the commands that they printed, and start them again.
4. On each other machine, install Caribou without the Lean part, and start a worker:

   ```
   cargo install --git https://github.com/akshatvasisht/caribou
   caribou worker
   ```

A machine that only submits jobs needs no worker. If a machine's Tailscale name is not its hostname, pass it to
`caribou worker`, with `_` for each dash.

### Coding agents

To let Claude Code use Caribou in every project, link the skill:

```
mkdir -p ~/.claude/skills && ln -s "$PWD/skills/caribou" ~/.claude/skills/caribou
```

## Usage

| Task | Command |
|---|---|
| Run a command | `caribou run -- cargo test` |
| Get back what it makes | `caribou run --out dist -- npm run build` |
| Send a file that Git ignores | `caribou run --in labels.csv -- ./train.sh` |
| Split work over machines | `caribou run --parts 4 -- pytest --splits 4 --group {part}` |
| Show the machines and jobs | `caribou status` |
| Follow, inspect, or cancel a job | `caribou attach JOB`, `caribou status JOB`, `caribou cancel JOB` |

`caribou help` lists the other commands, and `caribou help run` all options.

Packages such as `node_modules` are not sent. A setup script in the project's `t3.json` installs them once in each
copy of the project:

```json
{ "scripts": [{ "name": "Setup", "command": "npm ci", "runOnWorktreeCreate": true }] }
```

## Configuration

Settings go into `~/.config/caribou/settings.json`, and [defaults.json](defaults.json) lists them all. This example
lends six cores of one machine, and none until its keyboard and mouse have been idle for 10 minutes. This works on
Linux, and on Windows in WSL. When its owner returns, its jobs start again on another machine:

```json
{ "machines": { "desktop": { "cores": 6, "yields_to_owner": true } } }
```

Restart the services to apply a change.

## Updating

All machines must run the same version. Run `caribou drain MACHINE` for each, which waits for its last job. Then update
and restart them all, and run `caribou undrain MACHINE` for each. Going back to an older version may not be possible.

## How it works

- The **coordinator** runs on one machine and keeps the queue, the history, and the code and results of jobs.
- The **scheduler** is a separate Lean program that the coordinator asks where each job goes.
- A **worker** on each machine runs the jobs. If it loses contact with the coordinator, it stops them before they start
  elsewhere.

## Limitations

- A new command gets 1 GB of memory and is stopped if it uses more, unless you pass `--ram-mb`.
- GPU jobs need `--vram-mb`.
- Docker containers run outside a job's limits. Use `docker run --init` without `-d`, so that they stop with the job.
- While the coordinator is down no new jobs start, and running ones stop after a while.

## Contributing

[AGENTS.md](AGENTS.md) has the rules and checks.
