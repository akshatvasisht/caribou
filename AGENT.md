# Compute pool

One owner's spare machines, plus rented GPUs when allowed, running long non-urgent jobs.
Priorities in order: recovery, visibility, correct placement, easy expansion, speed.
Build and test only. Do not deploy, rent, or spend without the owner's approval.

This file holds rules that do not change as the code does. For anything else, read the source.
Do not write hardware specs, results, counts or versions into this file.

## What is where

| Path | Purpose |
|---|---|
| `lean/Kernel.lean` | Every scheduling decision, with proofs |
| `lean/Perf.lean` | Lease timing, option choice, layer splits, checkpoint interval, quality score |
| `lean/Config.lean` | Kernel settings: resource kinds and lease timing. The build fails if the timing is unsafe |
| `lean/Main.lean` | The kernel as a program: one JSON request per line in, one reply out |
| `lean/examples.jsonl` | One example of every request |
| `lean/Audit.lean` | Fails the build on unapproved axioms. Scenario checks |
| `lean/Shell.lean` | Designs to reuse for the worker |
| `tla/Pool.tla` | The protocol between machines and coordinator, with crashes and late messages |
| `tla/Broken.tla` | The protocol with one rule removed at a time |
| `src/coordinator.rs` | Event loop, database, job order |
| `src/worker.rs` | Heartbeats, lease, starting and stopping jobs |
| `src/main.rs` | The `pool` command |
| `settings.json` | Every setting that is not in `Config.lean`. No values in the code |
| `tests/` | Faults, job order, history replay, code style |

Checks, all of which must exit 0:

- `cd lean && lake build`
- `cd lean && python3 mutate.py` after changing a definition
- `cd tla && JAR=/path/to/tla2tools.jar python3 run.py` after changing the protocol
- `cargo fmt --check && cargo clippy --all-targets && cargo test`

Never weaken a theorem, add an axiom, use `sorry`, or turn off `warningAsError` to get a build
through. If a proof fails, the change is wrong or the owner decides.

Rust code has no comments except a `///` line for a constraint the code cannot show. Never excuse a
workaround in one: fix the cause or tell the owner. When a mistake repeats, make it impossible or add a
check that fails, rather than a line in this file.

## Parts to build

1. **Coordinator.** One process on one machine. Runs `poolkernel` and holds the database.
2. **Worker.** One per machine. Starts and stops jobs and watches for the owner.
3. **`pool` command.** `submit`, `status`, `cancel`. The same for people and coding agents, called
   submitters below. A submitter never chooses the machine.
4. **Cleanup script.** Deletes overdue rented machines. Build it only if renting is turned on.

Write these in Rust. Call the compiled Lean kernel. Do not rewrite it in Rust.
Connect everything over Tailscale. The coordinator host must be 64-bit and must not be a machine
that shuts down unexpectedly.

## Build order

Stop after each step, show the owner it working, and wait for approval to go on.

1. Create the repo from this folder and get every check above passing.
2. Coordinator, database, `pool` command and worker, with several fake workers on one development
   machine. Run sleep jobs. Then kill workers, kill jobs, fake reboots, drop connections and restart
   the coordinator, and show that every job still finishes. Needs no other hardware.
3. Build and run `poolkernel` on the real coordinator host. This can be done as soon as that host is
   available, before step 2 is finished.
4. Worker on one real machine, running one real job for several days with checkpoints.
5. The other machines, owner detection and measured speeds.
6. Splitting models across machines, then renting. Each only when the owner asks for it.

Setting up a machine (operating system, Tailscale, power recovery) belongs to a separate repo. This
one starts from a machine that is reachable and comes back on by itself.

## Coordinator rules

1. For each event: call `poolkernel` with the saved state, save the new state and the event in one
   SQLite transaction, then act or reply. Recovery is loading the last saved state.
2. Handle one event at a time.
3. `now` is Unix time in milliseconds. Do not start until the clock is synchronised. Some boards have
   no battery clock and boot with the wrong time. If `now` is well behind the saved clock, leases stop
   expiring: do not carry on, tell the owner. A sped-up test clock multiplies Unix time, so that a
   restart never sends it backwards.
4. Send `tick` at least once per heartbeat interval. Send `suspect` for a machine that has missed
   several heartbeats.
5. A refused event returns the state unchanged. Check the state; do not assume success.
6. Give up on a job after several attempts in a row that saved no new checkpoint: send `cancel` and
   tell the owner. The limit is a setting. An attempt that made progress resets the count, so an
   unreliable machine does not get a good job cancelled. A job that makes no checkpoints counts only
   its `fail` reports.
7. Record whether a closed job completed, was cancelled or gave up.
8. Copy the database to a second machine regularly, using SQLite's backup command. A restored copy
   may hold old job tokens. After restoring one, stop every worker's jobs and have each worker `join`
   again before placing anything. Tell the owner, since jobs closed after the copy was made will run
   again and jobs submitted after it are missing.
9. The coordinator may share a host with a power watchdog. Run them as separate services that
   restart on their own, with a memory limit on the coordinator. Neither may depend on the other.
   A different machine alerts the owner when that host goes quiet.

## Worker rules

1. **Start:** make sure none of this worker's jobs from before is still running, then send `join` with
   capacity read from the machine. `join` takes back everything recorded on that machine. Job names
   include the worker's name, so that workers sharing a machine never stop each other's jobs.
2. **Heartbeat:** send `renew` listing `[job, attempt]` for what is running or about to start. The
   reply lists what this machine should have. First stop everything not in the reply. Then start what
   is missing, but only once a heartbeat that listed it has been answered.
3. There are no separate start or stop messages. The heartbeat reply is the only instruction.
4. **Lease:** time it from when the answered heartbeat was sent, on a clock that does not jump and
   keeps counting while the machine sleeps. Check the wall clock too, and believe whichever says more
   time has passed. If `Config.workerLease` passes without a newer answer, stop all jobs.
5. **Attempt ended, for any reason:** send `complete` or `fail` and get the answer before the next
   heartbeat. Never start that attempt again, even if a reply still lists it.
6. **Owner returned:** stop jobs locally at once without waiting for the network. Send no heartbeat
   while stopping. Send `ownerActive` only after they have stopped. Send `ownerIdle` when free.
7. A stop must finish within `Config.stopTime`, by force if needed.
8. Send one message at a time and wait for the answer before the next. Retrying is safe.
9. Workers open the connection. The coordinator never connects to a worker.
10. Save each attempt's output to its own file. `status` shows where it is.

Power control outside this system has its own config, including how long to wait. Restarting a machine
early is safe for the pool and costs only the work since the last checkpoint. Waiting longer than
`Config.coordinatorLease` avoids killing jobs during a short network drop.

## Resources and permissions

- Resource order is `Config.kinds`. To add a kind, add it there.
- `demand` is the total for the job. `each` is the minimum on every machine that runs a part.
- Owned machines have `local` of 1 or more, enough for every job they might hold. Rented machines
  have 0. A job that may not be rented sets `each` for `local` to 1. The kernel then refuses it on
  any rented machine. This is the default.
- Bandwidth capacity is measured. Demand for a model is its size times target tokens per second.

## Choosing where a job runs

Oldest job first, and a retried job keeps its place. Smaller jobs may use what an older one cannot. Once a
job has waited `hold_after_minutes`, one machine able to run it takes no other work until it starts. Only
one machine is held at a time.

Until run times are measured, a job goes to the first machine with room. After that:

List the options the job is allowed, in this order, leaving out any that cannot work:

1. each owned machine, including waiting for a busy one
2. an owned machine with part of the model in system memory
3. split across owned machines on the same local network

Cost of an option = wait + startup + model load + run time, in one unit. Send the costs to `pick`. Its
answer is the choice; no answer means the job cannot run here. Renting is never in this list. It has
its own rule under Renting.

- The margin covers measurement error `e`: at least `100 × ((1+e)² − 1)`, rounded up. Take `e` from
  the spread of repeated runs.
- Run time comes from recent runs of that job type on that machine: median of the last few. With no
  history, measure the first minutes.
- For splits, send per-machine costs to `split`. Use `stream: true` for one request at a time and
  `false` for many overlapping requests. Several copies on separate machines is several jobs, not a
  split.
- For whole-machine jobs send `fill`, most important or largest first, each with its machines in
  order of preference. For splits send `place`.

Split models run on llama.cpp RPC with the layer counts from `split`. The main process connects to
the other machines, so this is the one inbound connection. Allow it only between those machines with
Tailscale rules. Never expose it to any other network.

## Submitting and access

- No keys until renting. The coordinator listens only on its own machine until it checks callers with
  Tailscale: worker messages only from machines tagged for the pool, each for itself alone, and
  submissions only from the owner's devices.
- Each submission carries a submitter name. It is a label for `status`, not proof of who sent it.
- With renting, each coding agent gets one line in a key file kept out of git: name, key, money limit,
  allowed job types, optional expiry. Adding a line grants access. Deleting it revokes. A money limit of
  0 means never rent. Coding agents never see the cloud provider key.
- A job can act as the worker on its own machine unless it runs as a different user. On real machines
  jobs run as their own limited user.
- `submit` takes the job, its needs and its type. Two optional fields, a maximum rental cost and what
  finishing sooner is worth in money, matter only when renting is on. It does not name a machine.
- `status` answers on request from the saved state and event history. It is the only view, for people
  and coding agents alike.

## Renting

Off by default. A setting turns it on. A job may be offered a rented machine only when either:

- no owned machine, or split across them, could ever run it, or
- the job states what finishing sooner is worth, and that is more than the full rental cost.

A busy owned machine is not a reason by itself. Ask the owner before each rental and show the job, the
reason, the price and the maximum cost. A second setting may allow renting without asking.

1. The coordinator does this itself with two provider calls: create and delete. No separate service,
   command or endpoint.
2. Before creating, reserve price × maximum lifetime. Refuse if that would pass the job's maximum,
   the submitter's limit or the overall limit. Reservations count until deletion, then become the real
   cost. Retries of a job count towards the same maximum.
3. Save the reservation before calling the provider. Tag every machine with the job and an expiry.
4. The startup script joins Tailscale and starts the worker. It is then an ordinary machine with
   `local` 0.
5. Delete it when its job closes. Deleting is the only thing that stops charges; powering off is not.
6. The cleanup script runs on a different machine from the coordinator, with its own provider key. On a
   schedule it lists tagged machines and deletes any past expiry, whatever the coordinator says. If
   the provider can delete a machine automatically after a time limit, set that as well.
7. Set the provider's spending alert. It warns only.

## Files and checkpoints

- The pool does not store results. A job writes them where it chooses, using `POOL_JOB` and
  `POOL_ATTEMPT` if attempts must not overwrite each other. The pool keeps only the text a job prints.
- One owned machine is the store for checkpoints and the owner's private Git repositories. Keep a second
  copy elsewhere of anything that cannot be recreated.
- Inputs and checkpoints move with `rsync` over Tailscale, using its bandwidth limit.
- A checkpoint is usable only once fully copied off the machine and verified.
- Checkpoint interval: `√(2 × time to save × average time between outages)` for that machine, from its
  logged outages. Less reliable machines therefore checkpoint more often.
- How long to keep heartbeat history and printed text is one setting, `keep_days`.

## Testing

One harness: feed lists of events to `poolkernel` and check the states. Use it for simulation, for
injected faults and for replaying the real event history.

- Faults: kill a worker, kill a job, reboot quickly, drop the network, return the owner mid-job,
  repeat and delay messages, stop the coordinator, lose one machine of a split.
- Compare with round-robin, bin-packing and idle-only placement on the same seeded scenarios.
- Score one-at-a-time runs against `Sched.finish_floor`.
- Test jobs: sleep, processor load, memory-bandwidth load, small model, random crash, checkpoint and
  resume, small split model.
- Timing: discard the first run, then report median and spread.

## What the proofs do not cover

The worker, the network, the database, the provider, the JSON reading in `Main.lean`, and whether
measured costs are right. The TLA+ check covers small numbers of machines and jobs. It treats each
heartbeat exchange as one step; worker rules 2 and 4 are what make that true.
