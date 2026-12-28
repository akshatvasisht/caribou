<p align="center">
  <img src="logo.svg" alt="Caribou logo" width="128" height="128">
</p>

<h1 align="center">Caribou</h1>

<p align="center">A job scheduler for your Linux machines.</p>

Caribou runs a shell command on whichever of your machines should finish it first. It sends your project as it is,
uncommitted changes included, and brings back the files that you name. It is designed for coding agents and works from any
shell.

```
$ caribou run -- cargo test
caribou: job 1798182179123 placed on desktop
   Compiling caribou v0.1.0
   ...
test result: ok. 6 passed; 0 failed
caribou: job 1798182179123 completed after 10 s, exit code 0
```

`caribou help` lists the commands, and [the skill](skills/caribou/SKILL.md) tells coding agents how to use them.

## How it works

One machine runs the coordinator, which keeps the queue and the results. Each machine that takes jobs runs a worker.

- **A job goes where it should end first,** not to whatever is free. Caribou remembers how long a command took on each
  machine, so it may wait a minute for the fast one instead of starting at once on a slow one.
- **It books what the command used before.** Cores and memory come from earlier runs. A new command gets one core and
  1 GB, and going over its memory stops that job, not the machine.
- **A lost machine costs one attempt.** A worker that cannot reach the coordinator stops its jobs, and only then do they
  start elsewhere, with `--resume` from their last save.
- **A lost coordinator costs time.** Nothing new starts, and running jobs stop after a while. The queue is on disk and
  continues when it is back.
- **The scheduler is proved, not just tested.** It is a separate program in Lean, which does not build unless the proofs
  hold: it never books more than a machine lends and never loses a job. A TLA+ model checks that no job runs on two
  machines at once, whatever messages are lost. The rest is ordinary Rust with tests.

## Install and update

> **Security:** jobs run as your user, without a sandbox. With several machines, every user and program on your Tailscale
> devices can submit jobs.

Requirements:

- Linux with systemd (WSL works too)
- Git 2.41 or newer
- [Rust](https://rustup.rs), and on the first machine [Lean](https://lean-lang.org/install/), to build it
- [Tailscale](https://tailscale.com) if you have several machines, signed in as the same user on each

**First machine:** install both programs, and link the skill for Claude Code.

```
git clone https://github.com/akshatvasisht/caribou && cd caribou
cargo install --path .
(cd lean && lake build) && install lean/.lake/build/bin/cariboukernel ~/.cargo/bin
mkdir -p ~/.claude/skills && ln -s "$PWD/skills/caribou" ~/.claude/skills/caribou
```

If there will be more machines, let it listen on its Tailscale address. Then start the two services:

```
mkdir -p ~/.config/caribou
echo "{\"listen\": \"$(tailscale ip -4):7171\"}" > ~/.config/caribou/settings.json
caribou coordinator
caribou worker
```

Run `loginctl enable-linger` once on each machine, or Caribou stops when you log out. In WSL, start a shell whenever
Windows starts, and set `instanceIdleTimeout=-1` in the `[general]` part of
[.wslconfig](https://learn.microsoft.com/windows/wsl/wsl-config), or Windows ends it once the last shell is closed.

**More machines:** copy that `settings.json` to each, and start a worker unless it only submits jobs.

```
cargo install --git https://github.com/akshatvasisht/caribou
caribou worker
```

**Settings:** [defaults.json](defaults.json) lists them all. This one lends six cores of a machine, and none until its
keyboard and mouse have been idle for 10 minutes. Restart the services to apply a change, with the commands that they
printed.

```json
{ "machines": { "desktop": { "cores": 6, "yields_to_owner": true } } }
```

**Update:** all machines must run the same version. Run `caribou drain MACHINE` for each, which waits for its last job.
Install the new version and restart the services everywhere, then run `caribou undrain MACHINE` for each. Going back to an
older version may not be possible.
