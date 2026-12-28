# Caribou

A job scheduler for one person's machines on one Tailscale network, used mainly by coding agents. A Rust program does
the work, and a kernel in Lean, `cariboukernel`, takes every scheduling decision.

Priorities in order: recovery, a simple command, starting fast, correct placement, visibility.

## Scope

- Caribou does what needs a view of all machines, and looks after its own data. Leave out what the command or another
  tool can do, such as sandboxing, trying a failed command again, alerts, or setting up a machine.
- It owns jobs: a command and its booked resources, not what is inside. Code travels by Git, never by syncing folders.
- Challenge every new flag, setting, file and dependency.

## Checks

Needs Rust, Lean, Python, a systemd user session, and Java with `tla2tools.jar`. Build the kernel before the Rust tests,
and run those with nothing else going on, since the other checks use every core and upset their timing.

```
(cd lean && lake build)
cargo fmt --check && cargo clippy --all-targets && cargo test
(cd lean && python3 mutate.py)                  # after changing a Lean definition
(cd lean && python3 compare.py)                 # after changing how a machine is chosen
JAR=/path/to/tla2tools.jar python3 tla/run.py   # after changing the protocol
```

## Code

- If a proof fails, the change is wrong. Never weaken a theorem to get a build through.
- Change the TLA+ model before the code when a change touches who may run what, leases, joins or attempt numbers.
- A new scheduling rule belongs in Lean, and a new setting's value in `defaults.json`, or in `Config.lean` if a proof
  needs it.
- Put a rule where breaking it fails: a type, else a `const` assertion, else a test. Write a comment only for a fact
  from outside that none of these can show. A `///` on an argument is its help text.
- An error names what failed and where, says if a job was submitted or ran, and ends with what to do.
- `skills/caribou` tells agents in other projects when to use Caribou. Keep it to what `caribou help` cannot say.
- This file holds rules that no check enforces: no plans, results, counts, versions or lists of files.
- Commits: `type: short summary`, as in `git log`. A body says only what the diff cannot show. No credit to an AI.

## Rules that no check would catch

- **Coordinator:** save the new state and the event in one transaction before acting or replying. It handles one event
  at a time.
- A refused event can still move the clock and end leases, so use the state that comes back.
- The kernel takes a long silence for an absence of the coordinator, which counts against no lease. So send `fill` at
  least once per heartbeat interval.
- A sped-up test clock multiplies Unix time, so that a restart never sends it backwards.
- **Worker:** workers open every connection. The coordinator never connects to a worker.
- The reply to a heartbeat is the only instruction there is. `news` just says to ask now: it starts and stops nothing,
  so losing or repeating it is harmless.
- Any new message that takes jobs back must be numbered as `join` is. A late one would take back jobs that are running.
- Everything slow for one job runs in its runner, inside that job's limits, never in the worker's main loop, which must
  keep sending heartbeats.
- Failing to measure or to read output never stops a job. Failing to stop one ends the worker, because systemd then
  stops them all.
- Memory is a hard cap because it cannot be taken back from a running job. Processor time is a share, so that a job
  alone may use the whole machine.
- **Failure:** one failure costs the smallest thing it can: a request before an attempt, an attempt before a job, a job
  before a machine, a machine before the pool. `caribou status` says what failed.
- **Saved progress** is asked for with `--resume`, not assumed from `--out`: a command that only adds to its output
  would repeat part of it. It is not kept in Git, which holds deleted data for days.
- **History:** keep one row per attempt for good, and no averages.
- **Placement:** add no margins or tuned numbers without a measured gain. Those tried did no better on varied jobs.
- The kernel and the models cover jobs of several parts, which the program does not use yet. That is not dead code.

## Testing

Use the cheapest tool that can show the fault, before writing the code:

1. **Lean** for a decision: anything computed from facts alone. A theorem if breaking the rule would lose work, run a
   job twice, use a machine it may not, or leave a job stuck, and only about something the program runs. A scenario in
   `Audit.lean` for a preference. Each new rule gets a line in `mutate.py`.
2. **TLA+** for an order of events between machines: lost, late or repeated messages and crashes. Keep the bounds small
   enough to finish in a minute or two.
3. **A scripted coordinator or machine** to show that the Rust obeys a rule of the protocol, which a model cannot.
4. **Real processes** only for what the others cannot see: systemd, Git, SQLite, memory limits, time.

A test earns its place by failing when a rule is removed and nothing cheaper does. Remove the rule and look before
adding a test or deleting one. The proofs do not cover the worker, network, database, or `Main.lean`.
