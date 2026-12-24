<p align="center">
  <img src="logo.svg" alt="Caribou logo" width="220">
</p>

<h1 align="center">Caribou</h1>

<p align="center">Runs commands on whichever of your machines suits them best.</p>

```
caribou run -- cargo test
```

Caribou sends your code, uncommitted changes included, to a machine with room. It shows the output live and exits with
the command's own exit code. It is made for coding agents, which would otherwise all run their builds and tests on
one machine, and it works as well by hand.

Caribou travel in great herds, and further than any other land animal.

> **Status:** tested on one machine. Not yet tried on several real ones.

## What it does

- **Survives failures.** If a machine crashes or drops off the network, the job runs again on another.
- **Books resources.** Each job has cores, memory and GPU memory set aside. Caribou learns cores and memory from past
  runs, but not GPU memory.
- **Picks the faster machine,** from how long the same command took on each.
- **Continues long jobs** from their last saved progress, with `--resume`.
- **Needs no keys.** Machines talk over your own [Tailscale](https://tailscale.com) network, and only your devices are
  answered.

The rules that keep a job from being lost or run twice are proved in Lean. The protocol between machines is checked
in TLA+.

## Install

Every machine needs Linux with systemd, and Git 2.41 or newer. To build, you also need [Rust](https://rustup.rs) and
[Lean](https://lean-lang.org/install/).

1. Build and install it:

   ```
   (cd lean && lake build)
   cargo install --path .
   mkdir -p ~/.config/caribou
   ```

2. Write `~/.config/caribou/settings.json` with these three settings:

   | Setting | Value |
   |---|---|
   | `listen` | Address and port of the machine that coordinates, the same on every machine |
   | `kernel` | Full path of `lean/.lake/build/bin/cariboukernel` |
   | `data` | Full path of a folder for Caribou's own files |

   [defaults.json](defaults.json) has everything else. To change a setting, put it in your file too. For example, this
   lends six cores of one machine, and gives that machine no work while you are using it:

   ```
   "machines": { "desktop": { "cores": 6, "yields_to_owner": true } }
   ```

   Each program reads the file on its own machine when it starts. After a change, stop it with the command it showed
   then, and start it again. Do the same on every machine after installing another version: two versions do not
   understand each other.

3. Start it. Both commands keep running in the background:

   ```
   caribou coordinator      # on one machine
   caribou worker NAME      # on each machine that runs jobs
   caribou status           # shows the machines, what they lend, and why a job waits
   ```

   With Tailscale, `NAME` is the machine's Tailscale name, with `_` for each dash. Run `loginctl enable-linger` once
   on each machine to keep Caribou running while you are logged out. After a reboot, run the same commands again.

4. To tell Claude Code about Caribou in all your projects, link the skill:

   ```
   mkdir -p ~/.claude/skills && ln -s "$PWD/skills/caribou" ~/.claude/skills/caribou
   ```

## Use

| To | Run |
|---|---|
| Bring back what a command made | `caribou run --out dist -- npm run build` |
| Send a file that Git ignores | `caribou run --in labels.csv -- ./train.sh` |
| Use a dataset that some machines have | `caribou run --in /data/images -- ./train.sh` |
| Book GPU memory | `caribou run --vram-mb 8000 -- ./train.sh` |
| Continue if the machine is lost | `caribou run --resume ckpt -- ./train.sh` |
| Run a test suite in four parts at once | `caribou run --parts 4 -- pytest --splits 4 --group {part}` |
| Follow a job again | `caribou attach 12` |
| See machines and jobs, or one job | `caribou status`, `caribou status 12` |
| Stop a job | `caribou cancel 12` |

`caribou help` lists the commands, and `caribou help run` its options.

- **Files Git ignores are not sent** unless `--in` names them, and then again with every job. What a new copy of the
  project needs, such as packages, goes in a setup script in `t3.json`. It runs once in each copy, and again when the
  script changes:

  ```
  { "scripts": [{ "name": "Setup", "command": "npm ci", "runOnWorktreeCreate": true }] }
  ```

- **Large data stays where it is.** Put it outside the project, at the same full path on each machine that should use
  it. With `--in` and that path, the job runs only on machines that have it, and waits if none does.
- **`--out` brings back only what this job made.** Its path is emptied first, except for files that are part of the
  code. Name the file, not the folder, if that folder is also a build cache: `--out target/release/app`. A file of
  the code that you changed while the job ran is not replaced: Caribou says so instead.
- **Exit code 125** means that the command did not run to its own end, or that what it made at `--out` is not here,
  for the reason shown. Any other code is the command's own, also if it did not make what `--out` names.

> **Warning:** jobs run as you and can reach your files. Run only code you trust. With Tailscale, every user and
> program on your devices counts as you.

## Develop

Rules and checks are in [AGENTS.md](AGENTS.md).
