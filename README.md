<p align="center">
  <img src="logo.svg" alt="Caribou logo" width="180">
</p>

<h1 align="center">Caribou</h1>

<p align="center">A job scheduler and load balancer for your own Linux machines.</p>

Caribou runs shell commands as jobs on a pool of machines. It picks a machine with free capacity, sends your working
tree there, streams the output, and returns the command's exit code. It is designed for coding agents and works from any
shell.

```
$ caribou run -- cargo test
caribou: job 6 placed on desktop
   Compiling caribou v0.1.0
   ...
test result: ok. 6 passed; 0 failed
caribou: job 6 completed after 10 s, exit code 0
```

## Features

- **Load balancing.** Caribou prefers the machine where the command runs fastest, judged by its past runs, or by a
  short speed test of the machine if it has not run there.
- **Resource reservations.** Each job reserves cores, memory, and GPU memory. Caribou estimates the cores and memory
  from earlier runs.
- **Fair scheduling.** Submitters take turns, so a large batch does not block a single job.
- **Fault tolerance.** Heartbeats and leases detect a lost machine, and Caribou retries its jobs on another one.
- **Checkpointing.** A retried job can resume from its last checkpoint.
- **Job arrays.** One command can run as several parallel tasks.
- **Build caching.** Each machine keeps a project's dependencies and build files between jobs.
- **Tailscale authentication.** There are no keys or accounts to manage.
- **Formal verification.** The scheduler's safety properties are proved in Lean. Its protocol is model-checked in TLA+.

## Architecture

- The **coordinator** runs on one machine. It keeps the job queue in SQLite and assigns jobs to workers.
- A **worker** runs on each machine. It connects to the coordinator, runs jobs under systemd, and reports the results.
- The **kernel** makes every scheduling decision. It is a separate Lean program that the coordinator calls.

## Getting started

> **Security:** jobs run as your user, without a sandbox. With [Tailscale](https://tailscale.com), every user and
> program on your devices can submit jobs.

You need Linux with systemd, Git 2.41 or newer, [Rust](https://rustup.rs), and [Lean](https://lean-lang.org/install/).

1. Build and install Caribou on each machine:

   ```
   git clone https://github.com/akshatvasisht/caribou && cd caribou
   (cd lean && lake build)
   cargo install --path .
   loginctl enable-linger   # keep the services running after logout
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
   of them.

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
| Reserve GPU memory | `caribou run --vram-mb 8000 -- ./train.sh` |
| Resume from a checkpoint | `caribou run --resume ckpt -- ./train.sh` |
| Run a job array | `caribou run --parts 4 -- pytest --splits 4 --group {part}` |

`caribou help run` lists all options.

- **Dependencies.** Caribou does not send files that Git ignores, such as `node_modules`. Install them with a setup
  script in `t3.json`. It runs once per copy of the project, and again when the script changes:

  ```json
  { "scripts": [{ "name": "Setup", "command": "npm ci", "runOnWorktreeCreate": true }] }
  ```

- **Exit code 125.** Caribou could not finish the job or fetch its files, and it prints the reason. Any other exit code
  comes from the command.

## Configuration

[defaults.json](defaults.json) lists all other settings. Override any of them in your `settings.json`. This example
lends six cores of one machine, and none while someone is using it:

```json
"machines": { "desktop": { "cores": 6, "yields_to_owner": true } }
```

To apply new settings or an upgrade, stop each service with the `systemctl` command that it printed when it started.
Then start it again. After a reboot, start the services again. All machines must run the same version.

## Development

[AGENTS.md](AGENTS.md) has the rules and checks for contributors.
