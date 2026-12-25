<p align="center">
  <img src="logo.svg" alt="Caribou logo" width="180">
</p>

<h1 align="center">Caribou</h1>

<p align="center">A job scheduler and load balancer for your own Linux machines.</p>

Caribou runs a shell command on whichever of your machines should finish it first. It is designed for coding agents and
works from any shell.

```
$ caribou run -- cargo test
caribou: job 6 placed on desktop
   Compiling caribou v0.1.0
   ...
test result: ok. 6 passed; 0 failed
caribou: job 6 completed after 10 s, exit code 0
```

## Features

- **Job queue for uncommitted code.** Sends your working tree, streams the output, and returns the exit code.
- **Automatic estimates.** Run time, cores, and memory come from earlier runs of the same command.
- **Placement by finish time.** Accounts for machine speed, load, and queued work.
- **Failure recovery.** Jobs on a lost machine are rerun on another one.
- **Formal verification.** Proved in Lean: the scheduler never overbooks a machine or loses a job. Model-checked in
  TLA+: no job runs on two machines at once. The rest is tested.

Also: resource reservations (`--cores`, `--ram-mb`, `--vram-mb`), checkpointing (`--resume`), job arrays (`--parts`),
and fair sharing between submitters.

## Architecture

A **coordinator** on one machine keeps the queue in SQLite and asks the scheduler, a separate Lean program, where each
job goes. A **worker** on every machine runs the jobs under systemd.

## Getting started

> **Security:** jobs run as your user, without a sandbox. With [Tailscale](https://tailscale.com), every user and
> program on your devices can submit jobs.

You need Linux with systemd, Git 2.41 or newer, [Rust](https://rustup.rs), and [Lean](https://lean-lang.org/install/).

1. Build and install Caribou on each machine:

   ```
   git clone https://github.com/akshatvasisht/caribou && cd caribou
   (cd lean && lake build)
   cargo install --path .
   loginctl enable-linger   # start the services at boot and keep them after logout
   ```

2. Create `~/.config/caribou/settings.json` on each machine, with full paths:

   ```json
   {
     "listen": "127.0.0.1:7171",
     "kernel": "/home/you/caribou/lean/.lake/build/bin/cariboukernel",
     "data": "/home/you/.local/share/caribou"
   }
   ```

   `listen` is the address of the coordinator. For more than one machine, use the coordinator's Tailscale address on all
   of them. Machines with a Tailscale tag are refused.

3. Start the services. With Tailscale, `NAME` is the machine's Tailscale name, with `_` for each dash.

   ```
   caribou coordinator      # on one machine
   caribou worker NAME      # on every machine that runs jobs
   ```

4. Run a job. This one prints the name of the machine that ran it:

   ```
   caribou run -- hostname
   ```

To let Claude Code use Caribou in every project, link the skill:

```
mkdir -p ~/.claude/skills && ln -s "$PWD/skills/caribou" ~/.claude/skills/caribou
```

## Usage

| Task | Command |
|---|---|
| Submit a job without waiting for it | `caribou submit -- ./train.sh` |
| Follow a job | `caribou attach 12` |
| Show the pool, or one job | `caribou status`, `caribou status 12` |
| Cancel a job | `caribou cancel 12` |
| Fetch the files that a job makes | `caribou run --out dist -- npm run build` |
| Send a file that Git ignores | `caribou run --in labels.csv -- ./train.sh` |
| Use only machines that have a dataset | `caribou run --in /data/images -- ./train.sh` |

`caribou help run` lists all options.

- **Dependencies.** Caribou does not send files that Git ignores, such as `node_modules`. Install them with a setup
  script in `t3.json`. It runs once per copy of the project, and again when the script changes:

  ```json
  { "scripts": [{ "name": "Setup", "command": "npm ci", "runOnWorktreeCreate": true }] }
  ```

- **Limits.** A new command gets 1 GB of memory and is stopped if it uses more, unless you pass `--ram-mb`. Later runs
  book what it used. Cores are a share, not a limit. GPU memory is booked but not enforced.
- **Docker.** Containers run outside a job's limits, and Caribou does not see what they use. Run them with
  `docker run --init` and without `-d`, so that they stop with the job.
- **Exit code 125.** Caribou could not finish the job or fetch its files, and it prints the reason. Any other exit code
  comes from the command.

## Configuration

[defaults.json](defaults.json) lists all other settings. Override any of them in your `settings.json`. This example
lends six cores of one machine, and none while someone is using it:

```json
"machines": { "desktop": { "cores": 6, "yields_to_owner": true } }
```

To apply new settings or an upgrade, stop each service with the `systemctl` command that it printed when it started.
Then start it again. All machines must run the same version.

## Development

[AGENTS.md](AGENTS.md) has the rules and checks for contributors.
