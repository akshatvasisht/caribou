-------------------------------- MODULE Caribou --------------------------------
(***************************************************************************)
(* What the Lean kernel cannot see: machines and the coordinator are       *)
(* separate, learn things late, and die at any moment.                     *)
(*                                                                         *)
(* No action is ever forced, so "the coordinator or network is down for a  *)
(* while" is covered: it is a stretch in which no coordinator action runs. *)
(* Durable coordinator state: phase, loc, tok, dl, open.                   *)
(* Leases are countdowns, so time is unbounded. Clock drift and stop time  *)
(* are handled by the lease margin in Lean, not here.                      *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Nodes, Jobs, ShortLease, WorkerLease, CoordLease, MaxTok, MaxParts
ASSUME 1 <= ShortLease /\ ShortLease <= WorkerLease

\* Any length each time. The kernel takes as long as the attempt has run, within these limits.
Lease == [Jobs -> ShortLease..WorkerLease]
Margin == CoordLease - WorkerLease
Max(a, b) == IF a > b THEN a ELSE b

None == MaxTok + 1               \* "nothing running"
Tok  == 0..MaxTok

VARIABLES
  mach,    \* [Nodes -> {"up","owner","down"}]   the machine itself
  boot,    \* [Nodes -> BOOLEAN]   worker has not joined since it started or its owner came or went
  open,    \* [Nodes -> BOOLEAN]   coordinator believes it may place work here
  phase,   \* [Jobs -> {"queued","running","closed"}]
  loc,     \* [Jobs -> SUBSET Nodes]   machines holding a part
  tok,     \* [Jobs -> Tok]
  dl,      \* [Jobs -> [Nodes -> 0..CoordLease]]   coordinator's countdown per part
  run,     \* [Jobs -> [Nodes -> Tok \cup {None}]]   attempt really executing there
  wl,      \* [Jobs -> [Nodes -> 0..WorkerLease]]  worker's own countdown
  reps,    \* completion reports in flight: may be late or repeated
  ended    \* [Jobs -> [Nodes -> BOOLEAN]]   the current attempt has run there and stopped

vars == <<mach, boot, open, phase, loc, tok, dl, run, wl, reps, ended>>
Symm == Permutations(Nodes) \cup Permutations(Jobs)

Zero(S) == [x \in S |-> 0]
Init ==
  /\ mach = [n \in Nodes |-> "up"]     /\ boot = [n \in Nodes |-> FALSE]
  /\ open = [n \in Nodes |-> TRUE]
  /\ phase = [j \in Jobs |-> "queued"] /\ loc = [j \in Jobs |-> {}]
  /\ tok = Zero(Jobs)                  /\ dl = [j \in Jobs |-> Zero(Nodes)]
  /\ run = [j \in Jobs |-> [n \in Nodes |-> None]]
  /\ wl = [j \in Jobs |-> Zero(Nodes)] /\ reps = {}
  /\ ended = [j \in Jobs |-> [n \in Nodes |-> FALSE]]

(* ---- helpers ---- *)
StopAll(n) ==      \* everything on machine n stops
  /\ run' = [j \in Jobs |-> [run[j] EXCEPT ![n] = None]]
  /\ wl'  = [j \in Jobs |-> [wl[j]  EXCEPT ![n] = 0]]

TakeBack(S) ==     \* requeue the jobs in S with a new token
  /\ \A j \in S : tok[j] < MaxTok
  /\ phase' = [j \in Jobs |-> IF j \in S THEN "queued" ELSE phase[j]]
  /\ loc'   = [j \in Jobs |-> IF j \in S THEN {} ELSE loc[j]]
  /\ tok'   = [j \in Jobs |-> IF j \in S THEN tok[j] + 1 ELSE tok[j]]
  /\ dl'    = [j \in Jobs |-> IF j \in S THEN Zero(Nodes) ELSE dl[j]]

On(n) == {j \in Jobs : n \in loc[j]}
Unreported(n) == {j \in On(n) : ended[j][n] /\ [j |-> j, t |-> tok[j]] \in reps}
Current(j, n) == phase[j] = "running" /\ n \in loc[j] /\ run[j][n] = tok[j]

\* Part of every step. A new token is a new attempt, which has not ended anywhere.
Track == ended' = [j \in Jobs |-> [n \in Nodes |->
  /\ phase'[j] = "running" /\ tok'[j] = tok[j]
  /\ ended[j][n] \/ (run[j][n] = tok[j] /\ run'[j][n] # tok[j])]]

(* ---- coordinator ---- *)
Place(j, S) ==
  /\ phase[j] = "queued" /\ S # {} /\ Cardinality(S) <= MaxParts
  /\ \A n \in S : open[n] /\ On(n) = {}
  /\ phase' = [phase EXCEPT ![j] = "running"]
  /\ loc' = [loc EXCEPT ![j] = S]
  /\ dl' = [dl EXCEPT ![j] = [n \in Nodes |-> IF n \in S THEN ShortLease + Margin ELSE 0]]
  /\ UNCHANGED <<mach, boot, open, tok, run, wl, reps>>

Expire(j) ==
  /\ phase[j] = "running" /\ \E n \in loc[j] : dl[j][n] = 0
  /\ TakeBack({j})
  /\ UNCHANGED <<mach, boot, open, run, wl, reps>>

Cancel(j) ==
  /\ phase[j] # "closed"
  /\ phase' = [phase EXCEPT ![j] = "closed"] /\ loc' = [loc EXCEPT ![j] = {}]
  /\ dl' = [dl EXCEPT ![j] = Zero(Nodes)]
  /\ UNCHANGED <<mach, boot, open, tok, run, wl, reps>>

Deliver(r) ==
  /\ r \in reps /\ phase[r.j] = "running" /\ tok[r.j] = r.t   \* otherwise ignored
  /\ phase' = [phase EXCEPT ![r.j] = "closed"] /\ loc' = [loc EXCEPT ![r.j] = {}]
  /\ dl' = [dl EXCEPT ![r.j] = Zero(Nodes)]
  /\ UNCHANGED <<mach, boot, open, tok, run, wl, reps>>

\* The machine is taken out of the pool, which is refused while anything is placed on it.
Leave(n) ==
  /\ On(n) = {} /\ open' = [open EXCEPT ![n] = FALSE]
  /\ UNCHANGED <<mach, boot, phase, loc, tok, dl, run, wl, reps>>

(* ---- worker and coordinator exchange ---- *)
\* The reply lists what this machine should run. The worker stops everything else first,
\* then starts what is missing, except an attempt that has already ended here. Leases restart only
\* for what the worker actually has: what it runs, and what finished there and waits to be reported.
Heartbeat(n) ==
  /\ mach[n] = "up" /\ ~boot[n] /\ open[n]
  /\ \E Crashed \in SUBSET {j \in On(n) : ~Current(j, n)}, lease \in Lease :   \* not running, and it stays that way
       /\ {j \in On(n) : ended[j][n]} \subseteq Crashed
       /\ LET has == On(n) \ Crashed IN
          /\ run' = [j \in Jobs |-> [run[j] EXCEPT ![n] = IF j \in has THEN tok[j] ELSE None]]
          /\ wl'  = [j \in Jobs |-> [wl[j]  EXCEPT ![n] = IF j \in has THEN Max(wl[j][n], lease[j]) ELSE 0]]
          /\ dl'  = [j \in Jobs |-> [dl[j]  EXCEPT ![n] = IF j \in has \cup Unreported(n) THEN Max(@, lease[j] + Margin) ELSE @]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, reps>>

Unknown(n) ==      \* the reply says the machine is not in the pool, so the worker stops all and joins
  /\ mach[n] = "up" /\ ~boot[n] /\ ~open[n]
  /\ boot' = [boot EXCEPT ![n] = TRUE] /\ StopAll(n)
  /\ UNCHANGED <<mach, open, phase, loc, tok, dl, reps>>

Join(n) ==         \* first contact after the worker starts, or its owner returns or leaves
  /\ mach[n] # "down" /\ boot[n]
  /\ TakeBack(On(n))
  /\ boot' = [boot EXCEPT ![n] = FALSE] /\ open' = [open EXCEPT ![n] = (mach[n] = "up")]
  /\ UNCHANGED <<mach, run, wl, reps>>

(* ---- machines ---- *)
\* Also what happens when someone stops the worker.
OwnerReturns(n) == /\ mach[n] = "up" /\ mach' = [mach EXCEPT ![n] = "owner"] /\ StopAll(n)
                   /\ boot' = [boot EXCEPT ![n] = TRUE]
                   /\ UNCHANGED <<open, phase, loc, tok, dl, reps>>
OwnerLeaves(n)  == /\ mach[n] = "owner" /\ mach' = [mach EXCEPT ![n] = "up"]
                   /\ boot' = [boot EXCEPT ![n] = TRUE]
                   /\ UNCHANGED <<open, phase, loc, tok, dl, run, wl, reps>>
Crash(n)        == /\ mach[n] # "down" /\ mach' = [mach EXCEPT ![n] = "down"] /\ StopAll(n)
                   /\ UNCHANGED <<boot, open, phase, loc, tok, dl, reps>>
Boot(n)         == /\ mach[n] = "down" /\ mach' = [mach EXCEPT ![n] = "up"]
                   /\ boot' = [boot EXCEPT ![n] = TRUE]
                   /\ UNCHANGED <<open, phase, loc, tok, dl, run, wl, reps>>
ProcessDies(j, n) ==   \* the job dies, the machine does not notice or say so
  /\ run[j][n] # None
  /\ run' = [run EXCEPT ![j][n] = None] /\ wl' = [wl EXCEPT ![j][n] = 0]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, dl, reps>>
Finish(j, n) ==
  /\ run[j][n] # None
  /\ reps' = reps \cup {[j |-> j, t |-> run[j][n]]}
  /\ run' = [run EXCEPT ![j][n] = None] /\ wl' = [wl EXCEPT ![j][n] = 0]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, dl>>

Down(x) == IF x = 0 THEN 0 ELSE x - 1
WorkersTick ==     \* a worker whose own lease runs out stops itself
  /\ wl'  = [j \in Jobs |-> [n \in Nodes |-> Down(wl[j][n])]]
  /\ run' = [j \in Jobs |-> [n \in Nodes |-> IF wl[j][n] <= 1 THEN None ELSE run[j][n]]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, reps>>
Tick ==            \* time passes for everyone
  /\ \E j \in Jobs, n \in Nodes : dl[j][n] > 0 \/ wl[j][n] > 0
  /\ dl' = [j \in Jobs |-> [n \in Nodes |-> Down(dl[j][n])]] /\ WorkersTick
Away ==            \* time passes while the coordinator is away, which counts against no lease of its own
  UNCHANGED dl /\ WorkersTick

Step ==
  \/ \E j \in Jobs, S \in SUBSET Nodes : Place(j, S)
  \/ \E j \in Jobs : Expire(j) \/ Cancel(j)
  \/ \E r \in reps : Deliver(r)
  \/ \E n \in Nodes : \/ Heartbeat(n) \/ Unknown(n) \/ Join(n) \/ Leave(n)
                      \/ OwnerReturns(n) \/ OwnerLeaves(n) \/ Crash(n) \/ Boot(n)
  \/ \E j \in Jobs, n \in Nodes : ProcessDies(j, n) \/ Finish(j, n)
  \/ Tick \/ Away
Next == Step /\ Track

Spec == Init /\ [][Next]_vars

(* ---------------------------- must always hold --------------------------- *)
TypeOK ==
  /\ mach \in [Nodes -> {"up", "owner", "down"}] /\ boot \in [Nodes -> BOOLEAN]
  /\ open \in [Nodes -> BOOLEAN] /\ phase \in [Jobs -> {"queued", "running", "closed"}]
  /\ loc \in [Jobs -> SUBSET Nodes] /\ tok \in [Jobs -> Tok]
  /\ dl \in [Jobs -> [Nodes -> 0..CoordLease]] /\ wl \in [Jobs -> [Nodes -> 0..WorkerLease]]
  /\ run \in [Jobs -> [Nodes -> Tok \cup {None}]] /\ reps \subseteq [j : Jobs, t : Tok]
  /\ ended \in [Jobs -> [Nodes -> BOOLEAN]]
\* Nothing executes on a machine its owner is using.
OwnerFirst == \A n \in Nodes, j \in Jobs : mach[n] # "up" => run[j][n] = None
\* A machine never executes two jobs at once, even while the coordinator is out of date.
NoOverload == \A n \in Nodes : Cardinality({j \in Jobs : run[j][n] # None}) <= 1
\* An executing current attempt is where the coordinator thinks it is.
OnlyWherePlaced == \A j \in Jobs, n \in Nodes :
  (phase[j] = "running" /\ run[j][n] = tok[j]) => n \in loc[j]
\* A single-machine job never executes in two places at once.
\* A split job can: its surviving parts run on until their next heartbeat. The token stops them counting.
NoDoubleRun == MaxParts = 1 => \A j \in Jobs : Cardinality({n \in Nodes : run[j][n] # None}) <= 1
\* An attempt that has stopped on a machine, finished or not, never executes there again.
StartOnce == \A j \in Jobs, n \in Nodes : ended[j][n] => run[j][n] # tok[j]
Safety == TypeOK /\ OwnerFirst /\ NoOverload /\ OnlyWherePlaced /\ NoDoubleRun /\ StartOnce

(* ------------------------------ must happen ------------------------------ *)
\* Assumes only that time passes, that the coordinator keeps checking leases, and that a report arrives in
\* the end if its worker keeps sending it. It does not assume that anything finishes, reboots or sends heartbeats.
Fair == /\ Spec /\ WF_vars(Tick /\ Track) /\ \A j \in Jobs : WF_vars(Expire(j) /\ Track)
        /\ \A r \in [j : Jobs, t : Tok] : WF_vars(Deliver(r) /\ Track)
\* A part that is not executing gets executed or the job is taken back. It is never stranded.
NeverStranded == \A j \in Jobs, n \in Nodes, t \in 0..(MaxTok - 1) :
  (phase[j] = "running" /\ tok[j] = t /\ n \in loc[j] /\ run[j][n] = None)
    ~> (phase[j] # "running" \/ tok[j] # t \/ run[j][n] = t)
=============================================================================
