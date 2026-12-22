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
| `lean/Shell.lean` | Designs to reuse for the machine agent |
| `tla/Pool.tla` | The protocol between machines and coordinator, with crashes and late messages |
| `tla/Broken.tla` | The protocol with one rule removed at a time |

Checks, all of which must exit 0:

- `cd lean && lake build`
- `cd lean && python3 mutate.py` after changing a definition
- `cd tla && JAR=/path/to/tla2tools.jar python3 run.py` after changing the protocol

Never weaken a theorem, add an axiom, use `sorry`, or turn off `warningAsError` to get a build
through. If a proof fails, the change is wrong or the owner decides.

## Parts to build

1. **Coordinator.** One process on one machine. Runs `poolkernel` and holds the database.
2. **Agent.** One per machine. Starts and stops jobs and watches for the owner.
3. **`pool` command.** `submit`, `status`, `cancel`. The same for people and coding agents.
4. **Cleanup script.** Deletes overdue rented machines. Build it only if renting is turned on.

Write these in Rust. Call the compiled Lean kernel. Do not rewrite it in Rust.
Connect everything over Tailscale. The coordinator host must be 64-bit and must not be a machine
that shuts down unexpectedly.

## Build order

Stop after each step, show the owner it working, and wait for approval to go on.

1. Create the repo from this folder and get every check above passing.
2. Coordinator, database, `pool` command and agent, with several fake agents on one development
   machine. Run sleep jobs. Then kill agents, kill jobs, fake reboots, drop connections and restart
   the coordinator, and show that every job still finishes. Needs no other hardware.
3. Build and run `poolkernel` on the real coordinator host. This can be done as soon as that host is
   available, before step 2 is finished.
4. Agent on one real machine, running one real job for several days with checkpoints.
5. The other machines, owner detection and measured speeds.
6. Splitting models across machines, then renting. Each only when the owner asks for it.

Setting up a machine (operating system, Tailscale, power recovery) belongs to a separate repo. This
one starts from a machine that is reachable and comes back on by itself.

## Coordinator rules

1. For each event: call `poolkernel` with the saved state, save the new state and the event in one
   SQLite transaction, then act or reply. Recovery is loading the last saved state.
2. Handle one event at a time.
3. `now` is Unix time in milliseconds. Do not start until the clock is synchronised. Some boards have
   no battery clock and boot with the wrong time.
4. Send `tick` at least once per heartbeat interval. Send `suspect` for a machine that has missed
   several heartbeats.
5. A refused event returns the state unchanged. Check the state; do not assume success.
6. Give up on a job after several attempts in a row that saved no new checkpoint: send `cancel` and
   tell the owner. The limit is a setting. An attempt that made progress resets the count, so an
   unreliable machine does not get a good job cancelled. A job that makes no checkpoints counts only
   its `fail` reports.
7. Record whether a closed job completed, was cancelled or gave up.
8. Copy the database to a second machine regularly, using SQLite's backup command. A restored copy
   may hold old job tokens. After restoring one, stop every agent's jobs and have each agent `join`
   again before placing anything. Tell the owner, since jobs closed after the copy was made will run
   again and jobs submitted after it are missing.
9. The coordinator may share a host with a power watchdog. Run them as separate services that
   restart on their own, with a memory limit on the coordinator. Neither may depend on the other.
   A different machine alerts the owner when that host goes quiet.

## Agent rules

1. **Start:** make sure no job from before is still running, then send `join` with capacity read from
   the machine. `join` takes back everything recorded on that machine.
2. **Heartbeat:** send `renew` listing `[job, attempt]` for what is running or about to start. The
   reply lists what this machine should have. First stop everything not in the reply. Then start what
   is missing, but only once a heartbeat that listed it has been answered.
3. There are no separate start or stop messages. The heartbeat reply is the only instruction.
4. **Lease:** time it from when the answered heartbeat was sent, on a clock that does not jump. If
   `Config.workerLease` passes without a newer answer, stop all jobs.
5. **Job died:** drop it from the list and send `fail`. If `fail` is lost, the lease recovers the job.
6. **Owner returned:** stop jobs locally at once without waiting for the network. Send no heartbeat
   while stopping. Send `ownerActive` only after they have stopped. Send `ownerIdle` when free.
7. A stop must finish within `Config.stopTime`, by force if needed.
8. Send one message at a time and wait for the answer before the next. Retrying is safe.
9. Agents open the connection. The coordinator never connects to an agent.

Power control outside this system may restart a machine at once if a signal that does not use the
network, such as power draw, shows it is off. If it is on but unreachable, wait longer than
`Config.coordinatorLease` first, because its jobs may still be running.

## Resources and permissions

- Resource order is `Config.kinds`. To add a kind, add it there.
- `demand` is the total for the job. `each` is the minimum on every machine that runs a part.
- Owned machines have `local` of 1 or more, enough for every job they might hold. Rented machines
  have 0. A job that may not be rented sets `each` for `local` to 1. The kernel then refuses it on
  any rented machine. This is the default.
- Bandwidth capacity is measured. Demand for a model is its size times target tokens per second.

## Choosing where a job runs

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

- One settings file, one line per coding agent: name, key, money limit, allowed job types, optional
  expiry. Adding a line grants access. Deleting it revokes. A money limit of 0 means never rent.
- Each agent gets its key in its own environment. Agents never see the cloud provider key.
- `submit` takes the job, its needs and its type. Two optional fields, a maximum rental cost and what
  finishing sooner is worth in money, matter only when renting is on. It does not name a machine.
- `status` answers on request from the saved state and event history. It is the only view, for people
  and agents alike.

## Renting

Off by default. A setting turns it on. A job may be offered a rented machine only when either:

- no owned machine, or split across them, could ever run it, or
- the job states what finishing sooner is worth, and that is more than the full rental cost.

A busy owned machine is not a reason by itself. Ask the owner before each rental and show the job, the
reason, the price and the maximum cost. A second setting may allow renting without asking.

1. The coordinator does this itself with two provider calls: create and delete. No separate service,
   command or endpoint.
2. Before creating, reserve price × maximum lifetime. Refuse if that would pass the job's maximum,
   the agent's limit or the overall limit. Reservations count until deletion, then become the real
   cost. Retries of a job count towards the same maximum.
3. Save the reservation before calling the provider. Tag every machine with the job and an expiry.
4. The startup script joins Tailscale and starts the agent. It is then an ordinary machine with
   `local` 0.
5. Delete it when its job closes. Deleting is the only thing that stops charges; powering off is not.
6. The cleanup script runs on a different machine from the coordinator, with its own provider key. On a
   schedule it lists tagged machines and deletes any past expiry, whatever the coordinator says. If
   the provider can delete a machine automatically after a time limit, set that as well.
7. Set the provider's spending alert. It warns only.

## Files and checkpoints

- One owned machine is the store for checkpoints, outputs and the owner's private Git repositories.
  Keep a second copy elsewhere of anything that cannot be recreated.
- Inputs, outputs and checkpoints move with `rsync` over Tailscale, using its bandwidth limit.
- A checkpoint is usable only once fully copied off the machine and verified.
- Checkpoint interval: `√(2 × time to save × average time between outages)` for that machine, from its
  logged outages. Less reliable machines therefore checkpoint more often.
- Outputs go in a folder per attempt. Only the accepted attempt's folder becomes the result.

## Testing

One harness: feed lists of events to `poolkernel` and check the states. Use it for simulation, for
injected faults and for replaying the real event history.

- Faults: kill an agent, kill a job, reboot quickly, drop the network, return the owner mid-job,
  repeat and delay messages, stop the coordinator, lose one machine of a split.
- Compare with round-robin, bin-packing and idle-only placement on the same seeded scenarios.
- Score one-at-a-time runs against `Sched.finish_floor`.
- Test jobs: sleep, processor load, memory-bandwidth load, small model, random crash, checkpoint and
  resume, small split model.
- Timing: discard the first run, then report median and spread.

## What the proofs do not cover

The agent, the network, the database, the provider, the JSON reading in `Main.lean`, and whether
measured costs are right. The TLA+ check covers small numbers of machines and jobs. It treats each
heartbeat exchange as one step; agent rules 2 and 4 are what make that true.
