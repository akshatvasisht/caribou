# Dhole

Runs commands on whichever of your machines suits them best. Named after the
[dhole](https://en.wikipedia.org/wiki/Dhole), the Indian wild dog, which hunts in packs.

```
dhole run -- cargo test
```

Dhole sends your code, uncommitted changes included, to a machine with room, shows the output live, and
exits with the command's own exit code. It is made for coding agents that would otherwise all run their builds
and tests on one machine, and works as well by hand.

- **Survives failures.** If a machine crashes or drops off the network, the job runs again on another.
- **Books resources.** Each job has cores, memory and GPU memory set aside. Dhole learns the amounts from
  past runs.
- **Picks the faster machine** from how long the same command took on each.
- **Continues long jobs** from their last saved progress, with `--resume`.
- **Needs no keys.** Machines talk over your own [Tailscale](https://tailscale.com) network, and only your
  devices are answered.

The rules that keep a job from being lost or run twice are proved in Lean, and the protocol between machines is
checked in TLA+.

**Status:** tested on one machine. Not yet tried on several real ones.

## Install

Every machine needs Linux with systemd and Git. Building needs [Rust](https://rustup.rs) and
[Lean](https://lean-lang.org/install/).

```
(cd lean && lake build)
cargo install --path .
mkdir -p ~/.config/dhole && cp settings.json ~/.config/dhole/
```

In that copy, set `kernel` to the full path of `lean/.lake/build/bin/dholekernel`, `data` to a folder for
Dhole's own files, and `listen` to the address of the machine that will coordinate, the same on every machine.

```
dhole coordinator      # on one machine
dhole worker NAME      # on each machine that runs jobs
dhole status
```

Both keep running in the background. Run `loginctl enable-linger` once on each machine so that they also run while
you are logged out. With Tailscale, `NAME` is the machine's Tailscale name without dashes.

To tell Claude Code about Dhole in all your projects:

```
mkdir -p ~/.claude/skills && ln -s "$PWD/skills/dhole" ~/.claude/skills/dhole
```

## Use

```
dhole run --out dist -- npm run build                  # bring back what it made
dhole run --vram-mb 8000 --resume ckpt -- ./train.sh   # continue if its machine is lost
dhole status 12                                        # look at one job
```

`dhole help` lists everything. If the project has a `t3.json` with a setup script, it runs once in each new copy.

Jobs run as you and can reach your files, so run only code you trust.

## Develop

Rules and checks are in [AGENTS.md](AGENTS.md).
