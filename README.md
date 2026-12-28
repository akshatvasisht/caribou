<p align="center">
  <img src="logo.svg" alt="Caribou logo" width="128" height="128">
</p>

<h1 align="center">Caribou</h1>

<p align="center">A job scheduler for your Linux machines.</p>

Caribou runs a shell command on whichever machine should finish it first, judging by speed, load, and earlier runs of the
same command. It is designed for coding agents and works from any shell.

```
$ caribou run -- cargo test
caribou: job 1798182179123 placed on desktop
   Compiling caribou v0.1.0
   ...
test result: ok. 6 passed; 0 failed
caribou: job 1798182179123 completed after 10 s, exit code 0
```

- **Uses your code as it is.** Uncommitted changes are sent, and the files that you name come back.
- **Learns what a command needs,** and reserves that many cores and that much memory.
- **Recovers from failures.** If a machine is lost, its jobs run again on another one, from a checkpoint if they save one.
- **Shares fairly.** One project with many jobs does not block the others.
- **Formally verified.** Proved in Lean: the scheduler never overbooks a machine or loses a job. Model-checked in TLA+: no
  job runs on two machines at once.

`caribou help` lists the commands, and [the skill](skills/caribou/SKILL.md) tells coding agents how to use them.

## Install and update

> **Security:** jobs run as your user, without a sandbox. With several machines, every user and program on your Tailscale
> devices can submit jobs.

Requirements:

- Linux with systemd (WSL works too)
- Git 2.41 or newer
- [Rust](https://rustup.rs), and on the first machine [Lean](https://lean-lang.org/install/), to build it
- [Tailscale](https://tailscale.com) if you have several machines, signed in as the same user on each

**First machine:** install both programs, link the skill for Claude Code, and start the two services.

```
git clone https://github.com/akshatvasisht/caribou && cd caribou
cargo install --path .
(cd lean && lake build) && install lean/.lake/build/bin/cariboukernel ~/.cargo/bin
mkdir -p ~/.claude/skills && ln -s "$PWD/skills/caribou" ~/.claude/skills/caribou
caribou coordinator
caribou worker
```

**More machines:** on each, the first included, put the first machine's Tailscale address into
`~/.config/caribou/settings.json`:

```json
{ "listen": "100.101.102.103:7171" }
```

Restart both services on the first machine, with the commands that they printed. On the others, install only the main
program, and start a worker unless they only submit jobs:

```
cargo install --git https://github.com/akshatvasisht/caribou
caribou worker
```

If a machine's Tailscale name is not its hostname, pass it to `caribou worker`, with `_` for each dash.

**Settings:** [defaults.json](defaults.json) lists them all. This one lends six cores of a machine, and none until its
keyboard and mouse have been idle for 10 minutes. Restart the services to apply a change.

```json
{ "machines": { "desktop": { "cores": 6, "yields_to_owner": true } } }
```

**Update:** all machines must run the same version. Run `caribou drain MACHINE` for each, which waits for its last job.
Install the new version and restart the services everywhere, then run `caribou undrain MACHINE` for each. Going back to an
older version may not be possible.

## How it works

- The **coordinator** runs on one machine and keeps the queue, the history, and the code and results of jobs. While it is
  down no new jobs start, and running ones stop after a while.
- The **scheduler** is a separate Lean program that the coordinator asks where each job goes.
- A **worker** on each machine runs the jobs. If it loses contact with the coordinator, it stops them before they start
  elsewhere.
