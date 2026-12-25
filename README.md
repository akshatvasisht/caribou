<p align="center">
  <img src="logo.svg" alt="Caribou logo" width="180">
</p>

<h1 align="center">Caribou</h1>

<p align="center">A job scheduler for your own Linux machines.</p>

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

- **Uncommitted code.** Sends your working tree, streams the output, and returns the exit code and the files you name.
- **Placement by finish time.** Accounts for machine speed, load, queued work, and earlier runs of the same command.
- **Learned resource needs.** Reserves the cores and memory that earlier runs used, unless you set them.
- **Failure recovery.** Reruns the jobs of a lost machine on another one, from a checkpoint if the command saves one.
- **Fair sharing.** Submitters take turns, so one with many jobs does not block the rest.
- **Formal verification.** Proved in Lean: the scheduler never overbooks a machine or loses a job. Model-checked in
  TLA+: no job runs on two machines at once.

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

systemd keeps both running. To start them at boot, before you log in, run `loginctl enable-linger`.

### More machines

1. Put all machines in one Tailscale network. Machines with a Tailscale tag are refused.

2. On every machine, create `~/.config/caribou/settings.json` with the Tailscale address of the machine that runs the
   coordinator:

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
| Run a command and wait for it | `caribou run -- cargo test` |
| Fetch the files that it makes | `caribou run --out dist -- npm run build` |
| Send a file that Git ignores | `caribou run --in labels.csv -- ./train.sh` |
| Use only machines that have a dataset | `caribou run --in /data/images -- ./train.sh` |
| Reserve more memory | `caribou run --ram-mb 8000 -- cargo build` |
| Continue from a checkpoint after a failure | `caribou run --resume checkpoints -- ./train.sh` |
| Split work over machines | `caribou run --parts 4 -- pytest --splits 4 --group {part}` |
| Submit without waiting | `caribou submit -- ./train.sh` |
| Follow, inspect, or cancel a job | `caribou attach JOB`, `caribou status JOB`, `caribou cancel JOB` |
| Show the machines and jobs | `caribou status` |
| Empty a machine to work on it, and use it again | `caribou drain MACHINE`, `caribou undrain MACHINE` |

`caribou help run` lists all options.

**Dependencies.** Files that Git ignores, such as `node_modules`, are not sent. Install them with a setup script in
`t3.json`. It runs once per copy of the project, and again when the script changes:

```json
{ "scripts": [{ "name": "Setup", "command": "npm ci", "runOnWorktreeCreate": true }] }
```

## Configuration

Settings go into `~/.config/caribou/settings.json`. [defaults.json](defaults.json) lists them with their defaults. This
example lends six cores of one machine, and none while someone is using it:

```json
{ "machines": { "desktop": { "cores": 6, "yields_to_owner": true } } }
```

Restart the services to apply a change.

## Updating

All machines must show the same `caribou --version`, so update them together:

1. Run `caribou drain MACHINE` for each. It gives the machine no new jobs and returns when the last one has ended.
2. On each, stop the services, install the new version, and start the services again.
3. Run `caribou undrain MACHINE` for each.

The job history is kept, but you may not be able to go back to the old version.

## How it works

- The **coordinator** runs on one machine. It keeps the queue and history in SQLite, and code and results in a Git
  repository. The command line and the workers connect only to it.
- The **scheduler** is a separate Lean program that decides where each job goes. It keeps no state: the coordinator
  sends it the current state with each event, and saves the new state before acting on it.
- A **worker** runs on every machine that takes jobs. It runs each job in its own systemd scope and renews a lease on
  it with heartbeats. If it loses contact, it stops its jobs before their leases end, and only then do they start on
  another machine.

## Limitations

- **Memory.** A new command gets 1 GB and is stopped if it uses more, unless you pass `--ram-mb`.
- **Cores and GPUs.** Reserved cores are a share, not a limit. A job that reserves no GPU memory does not see
  the GPU through CUDA or ROCm. For one that does, the amount is not enforced.
- **Docker.** A container runs outside the job's limits. Use `docker run --init` without `-d`, so that it stops with the
  job.
- **Coordinator.** While it is down no new jobs start, and running ones stop when their leases end.

## Contributing

[AGENTS.md](AGENTS.md) has the rules and checks.
