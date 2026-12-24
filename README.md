<p align="center">
  <img src="logo.svg" alt="Dhole logo" width="220">
</p>

<h1 align="center">Dhole</h1>

<p align="center">Runs commands on whichever of your machines suits them best.</p>

```
dhole run -- cargo test
```

Dhole sends your code, uncommitted changes included, to a machine with room. It shows the output live and exits with
the command's own exit code. It is made for coding agents, which would otherwise all run their builds and tests on
one machine, and it works as well by hand.

The name is from the [dhole](https://en.wikipedia.org/wiki/Dhole), the Indian wild dog, which hunts in packs.

> **Status:** tested on one machine. Not yet tried on several real ones.

## What it does

- **Survives failures.** If a machine crashes or drops off the network, the job runs again on another.
- **Books resources.** Each job has cores, memory and GPU memory set aside. Dhole learns
  cores and memory from past runs, but not GPU memory.
- **Picks the faster machine,** from how long the same command took on each.
- **Continues long jobs** from their last saved progress, with `--resume`.
- **Needs no keys.** Machines talk over your own [Tailscale](https://tailscale.com) network, and only your devices are
  answered.

The rules that keep a job from being lost or run twice are proved in Lean. The protocol between machines is checked
in TLA+.

## Install

Every machine needs Linux with systemd, and Git. To build, you also need [Rust](https://rustup.rs) and
[Lean](https://lean-lang.org/install/).

1. Build and install it:

   ```
   (cd lean && lake build)
   cargo install --path .
   mkdir -p ~/.config/dhole
   ```

2. Write `~/.config/dhole/settings.json` with these three settings:

   | Setting | Value |
   |---|---|
   | `listen` | Address and port of the machine that coordinates, the same on every machine |
   | `kernel` | Full path of `lean/.lake/build/bin/dholekernel` |
   | `data` | A folder for Dhole's own files |

   [defaults.json](defaults.json) has everything else. To change a setting, put it in your file too. For example, this
   lends six cores of one machine, and gives that machine no work while you are using it:

   ```
   "machines": { "desktop": { "cores": 6, "yields_to_owner": true } }
   ```

3. Start it. Both commands keep running in the background:

   ```
   dhole coordinator      # on one machine
   dhole worker NAME      # on each machine that runs jobs
   dhole status           # shows the machines
   ```

   With Tailscale, `NAME` is the machine's Tailscale name without dashes. Run `loginctl enable-linger` once on each
   machine to keep Dhole running while you are logged out. After a reboot, run the same commands again.

4. To tell Claude Code about Dhole in all your projects, link the skill:

   ```
   mkdir -p ~/.claude/skills && ln -s "$PWD/skills/dhole" ~/.claude/skills/dhole
   ```

## Use

| To | Run |
|---|---|
| Bring back what a command made | `dhole run --out dist -- npm run build` |
| Book GPU memory | `dhole run --vram-mb 8000 -- ./train.sh` |
| Continue if the machine is lost | `dhole run --resume ckpt -- ./train.sh` |
| Follow a job again | `dhole attach 12` |
| See machines and jobs, or one job | `dhole status`, `dhole status 12` |
| Stop a job | `dhole cancel 12` |

`dhole help` lists everything.

- **Files Git ignores are not sent.** If the project has a `t3.json` with a setup script, it runs once in each new copy.
- **`--out` brings back the whole path,** including what earlier jobs of the project left in it. Have the command
  empty it first if that matters.
- **Exit code 125** means the command did not run to its own end, for the reason shown. Any other code is the
  command's own.

> **Warning:** jobs run as you and can reach your files. Run only code you trust. If `listen` is a local address such
> as `127.0.0.1`, every user of that machine can run jobs as you.

## Develop

Rules and checks are in [AGENTS.md](AGENTS.md).
