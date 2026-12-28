# Caribou

A job scheduler for one owner's machines on one Tailscale network. It takes a command, picks where it
runs, starts it fast, and recovers it. Its main users are coding agents in T3 Code. A Rust program does the work,
and a kernel in Lean, `cariboukernel`, takes every scheduling decision. "The pool" is the machines together.

Priorities in order: recovery, a simple command, starting fast, correct placement, visibility.

## Boundaries

- Build and test only. Do not push, deploy, rent, or spend without the owner's approval.
- Do not build renting, splitting one model across machines, or moving a running job until the owner asks.
- Challenge every new flag, setting, file and dependency.
- Caribou does what needs a view of all machines, and looks after its own data. Leave out what the command or another
  tool can do, such as sandboxing, trying a failed command again, or alerts.
- T3 Code owns conversations and their code. Caribou owns jobs: a command and its booked resources, not what is
  inside. Repos reach machines by Git, never by syncing folders. Setting up a machine belongs to a separate repo.

## Checks

Needs Rust, Lean, Python, and Java with `tla2tools.jar`. Build the kernel before the Rust tests, and run those with
nothing else going on, since the other checks use every core and upset their timing.

```
(cd lean && lake build)
cargo fmt --check && cargo clippy --all-targets && cargo test
(cd lean && python3 mutate.py)                  # after changing a Lean definition
(cd lean && python3 compare.py)                 # after changing how a machine is chosen
JAR=/path/to/tla2tools.jar python3 tla/run.py   # after changing the protocol
```

## Code

- Never weaken a theorem, add an axiom, use `sorry`, or turn off `warningAsError` to get a build through. If a proof
  fails, the change is wrong or the owner decides.
- Change the TLA+ model before the code when a change touches who may run what, leases, joins or attempt numbers.
- No scheduling rule belongs in Rust, and no setting's value in code: they are in `defaults.json`, or in `Config.lean`
  if a proof needs them.
- Put a rule where breaking it fails: a type, else a `const` assertion, else a test. A `///` line only says why, where
  the code cannot. It never says what the code does or excuses a workaround. On the arguments it is the help text.
- This file holds rules the code cannot show. No hardware, results, counts, versions or lists of files.
- Commits: `type: short summary`, as in `git log`. A body says only what the diff cannot show. No credit to an AI.

## The command

- `run` is `submit` then `attach`, one piece of code. It exits with the command's code, or 125 when the command did
  not run to its own end or succeeded without its results arriving, so that an agent does not try to fix code that is
  not broken or go on with an old result.
- Who submitted is read, never asked: `T3CODE_THREAD_ID` if set, else the project. Both are labels for `status` and
  for taking turns, not proof. A project is its main Git folder, the same for every worktree.
- An error names what failed and where, says if a job was submitted or ran, and ends with what to do.
- `forget` is refused while a machine has jobs: cut off is not dead, and they may still run there.
- `skills/caribou` tells agents in other projects when to use Caribou. Keep it to what `caribou help` cannot say.

## Coordinator rules

1. **Each event:** call `cariboukernel` with the saved state, save the new state and the event in one SQLite
   transaction, then act or reply. Recovery is loading the last saved state.
2. **One event at a time.**
3. **Clock:** `now` is Unix time in milliseconds. Do not start until the clock has been synchronised since boot. If
   `now` is well behind the saved clock, leases stop expiring: do not carry on, tell the owner. A sped-up test clock
   multiplies Unix time, so that a restart never sends it backwards.
4. **Filling:** send `fill` at least once per heartbeat interval. The kernel takes a long silence for an absence of
   the coordinator, which counts against no lease: a machine may have finished its job and found nobody to tell.
5. **Refusals:** a refused event returns the state unchanged. Check the state; do not assume success.
6. **Finished or retried:** a command that exits or crashes by itself is finished, whatever its exit code: send
   `complete` and keep the code. Attempts lost to a machine, a kill or a returning owner are retried, up to a limit
   in the settings. One stopped for using too much memory is finished: say what it booked, and let the submitter run
   it again with more. The kernel fixes a job's needs when it is submitted.
7. **Job numbers** are the time of submission in milliseconds, so that a new or restored database never gives one
   again.
8. **Queries:** a request may only look at open jobs. Finished ones are kept for good, so any query over all of them
   gets slower every day.

## Worker rules

1. **Start:** make sure none of this worker's jobs from before is still running, then send `join` with capacity read
   from the machine. A process that cannot be killed keeps the machine out. `join` takes back everything recorded on
   that machine. Joins are numbered and the coordinator accepts only the next one: a join delayed by the network would
   otherwise take back jobs that are running. Any new message that takes jobs back needs the same.
2. **Heartbeat:** send `renew` listing `[job, attempt]` for what is running, about to start, or ended and not yet
   reported. The reply lists what this machine should have, and is the only instruction there is. First stop
   everything not in it. Then start what is missing, but only once a heartbeat that listed it has been answered.
3. **Heartbeat before output,** which may be too much for a slow link.
4. **Lease:** time it from when the answered heartbeat was sent, on a clock that does not jump and keeps counting
   while the machine sleeps. Check the wall clock too, and believe whichever says more time has passed. Each job has
   its own lease, which grows while it runs. If that passes without a newer answer, stop the job.
5. **Attempt ended, for any reason:** send `complete` or `fail` until it is answered. Never start that attempt again,
   even if a reply still lists it.
6. **Owner returned** (only where the settings say `yields_to_owner`): stop jobs locally at once without waiting for
   the network. Send no heartbeat while stopping. Only after they have stopped, and what had finished is reported,
   send `join` with mode `ownerBusy`. When the owner leaves, send `join` with mode `up`.
7. **Stopping** must finish within `Config.stopTime`, by force if needed. That includes a request already timing out
   when the lease ends, so stop sending after the first one that fails.
8. **One message at a time:** send it and wait for the answer before the next. Retrying is safe.
9. **Workers open the connection.** The coordinator never connects to a worker.
10. **Limits:** memory is a hard cap at what the job booked, because it cannot be taken back from a running job.
    Processor time is a share, not a cap: a job alone may use the whole machine. GPU memory cannot be capped. Keep
    `ram_reserve_mb` free for the system.
11. **Worker gone:** jobs stop at once when their worker dies or hangs. systemd runs the worker, kills it if its main
    loop goes quiet for `Config.hangLimit`, and restarts it. The next worker reports what had finished. If someone
    stopped it, systemd sends those reports and, once the jobs are gone, the `join` of rule 6, so they start
    elsewhere.
12. **Output:** write each attempt's text to its own file and send new bytes with their position, so a repeat writes
    the same bytes to the same place. The rest goes before the attempt is reported. The coordinator keeps the only
    lasting copy.
13. **Tell me when something changes:** a request held open until there is news, so that an idle worker starts fast.
    The answer only means "send a heartbeat now" or "look for these paths". It starts and stops nothing, so losing,
    delaying or repeating it is harmless.
14. **Job runner:** everything slow for one job runs inside that job's limits, never in the worker's main loop,
    which must keep sending heartbeats. The runner fetches the code, runs setup, runs the command, saves results and
    measures run time and peak memory. Results carry the attempt number, and only those of the attempt reported
    complete are used.

## Choosing where a job runs

`Order.lean` is the rule. What it cannot say is why:

- Threads take turns, so one with many jobs cannot block the rest. In each turn, what has waited longest for its length
  goes first: quick jobs soon, a long one in the end, and new commands before both, so their time becomes known.
- Booked capacity decides what fits, and real use only chooses between machines that fit. An estimate never stops a
  job, and a job waits for a faster machine only to finish sooner.
- No margins or tuned numbers: those tried did no better, or worse, on varied jobs.

## When something fails

One failure costs the smallest thing it can: a request before an attempt, an attempt before a job, a job before a
machine, a machine before the pool. Say what failed in `caribou status`.

- **Whose fault** is recorded for each attempt. The command exited or used too much memory: the job's, so it is
  finished. Killed, could not start, or the machine itself ran out of memory: unknown, so try again. Machine lost:
  the same, counted apart with a higher limit, since it is rarely the job. Owner returned or cancelled: nobody's.
  Once a lease has run out the machine was lost, whatever it reports afterwards.
- **Try elsewhere first.** A job avoids a machine where it failed or was lost twice, and every job avoids one where
  several different jobs in a row could not run, until it has rested. Avoiding is a preference: if no other machine
  could take the job, it runs there anyway, so this can never strand a job.
- **Wait before trying again,** except after one lost machine. The wait doubles up to a limit, so a short outage does
  not use up every attempt.
- **The coordinator** answers heartbeats even when placing jobs fails: running jobs are worth more than waiting
  ones. A kernel that does not answer is killed and asked again. Only a database or clock it cannot trust ends the
  coordinator: going on could hand out a job twice. systemd starts it again, and workers keep their jobs until the
  lease ends. A broken or missing database is replaced by the last daily backup, or an empty one. Only history is
  restored: jobs that were open are closed, not run again, since they may have finished after the backup, and every
  worker must join again. An upgrade that cannot read the saved state does the same to the database it finds.
- **A nearly full disk** on the coordinator's host: code, results and all but the start of each output wait, and with
  them the reports of finished jobs, so that the database can still save. Before a `join`, which would run
  them again, those are sent without the rest of their output.
- **The worker** tells "refused" from "no answer". A refused report is kept and sent again later, and heartbeats go
  on. Failing to measure or to read output never stops a job. Failing to stop one ends the worker, because systemd
  then stops them all.
- **A machine that makes commands exit with an error** looks like a failing command. After an error the runner
  checks the disk and, if the job booked it, the GPU, and blames the machine if one is unwell. For the rest, code
  that went wrong on one machine is tried on another when it is submitted again, and passing there counts against
  the first. Only a job that finishes well clears a machine.

## Code, output and history

- **Git carries both ways,** through one store on the coordinator's host. Code out: a snapshot including uncommitted
  changes, so a job can start with the submitter's machine off. Results back: what `--out` names, to the same place
  in the submitter's project. If the submitter is away it waits for `attach`, which also brings a result back again if
  none of it is there any more.
- A result over a size limit stays on its machine and Caribou prints where. Output over it loses its middle, not its
  end. Submodules and Git LFS files are sent whole, so no machine needs access to where they come from.
- **Edits are never lost:** a result does not replace a file of the sent code that was edited here since.
- **Data outside the project is never moved:** `--in` limits the job to machines that have it. Workers look for a path
  when a job asks, so there is no list to keep true, and any storage or network works.
- **Saved progress** (`--resume`) goes to the coordinator while the command runs, whole or not at all, and for a
  limited part of the time. An attempt starts from the last save, or from none: never from files an earlier job
  left. Only the attempt placed now may save, so a late one cannot replace newer progress. It is asked for, not
  assumed from `--out`: a command that only adds to its output would repeat part of it. It is not kept in Git, which
  holds deleted data for weeks. A save is deleted when its job closes. A run that continued is not used to learn how
  long the command takes.
- A machine keeps its copy of a project, with packages and build caches, and fetches only changes. Two running jobs
  never share a copy. Unused copies go after a set time, or one by one while the disk is nearly full.
- **Setup:** run the project's setup script from `t3.json`, the one T3 Code runs for a new worktree, once in each copy
  and again from a clean one when it changes. It installs packages and copies secrets from that machine.
- **Attempt log:** one row per attempt, kept for good. Store no averages.

## Access

- No keys. The coordinator listens on its own machine's address. At a local one, it answers only the user who started
  it. In Tailscale, it answers only the owner's untagged devices, and a worker speaks for its own machine alone, so it
  is named after it, with `_` for a dash. A caller that cannot be identified gets no answer, which is not a refusal.
  Callers check in turn that the coordinator is the owner's, before they send anything.
- Jobs run as the owner, as the agents already do. A bad job can reach the owner's files.

## Testing

Use the cheapest tool that can show the fault, before writing the code:

1. **Lean** for a decision: anything computed from facts alone. A theorem if breaking the rule would lose work, run
   a job twice, use a machine it may not, or leave a job stuck, and only about something the program runs. A
   scenario in `Audit.lean` for a preference. Each new rule gets a line in `mutate.py`.
2. **TLA+** for an order of events between machines: lost, late or repeated messages and crashes. Keep the bounds
   small enough to finish in a minute or two.
3. **A scripted coordinator or machine** to show that the Rust obeys one rule of the protocol. A model cannot show
   that. Each rule in `Wire.tla` has one.
4. **Real processes** only for what the others cannot see: systemd, Git, SQLite, memory limits, time.

A test earns its place by failing when a rule is removed and nothing cheaper does. Remove the rule and look before
adding a test or deleting one. The proofs do not cover the worker, network, database, or `Main.lean`.
