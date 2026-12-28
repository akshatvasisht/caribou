-------------------------------- MODULE Caribou --------------------------------
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS Nodes, Jobs, ShortLease, WorkerLease, CoordLease, MaxTok, MaxParts
ASSUME 1 <= ShortLease /\ ShortLease <= WorkerLease

Lease == [Jobs -> ShortLease..WorkerLease]
Margin == CoordLease - WorkerLease
Max(a, b) == IF a > b THEN a ELSE b

None == MaxTok + 1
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
  reps,    \* reports of attempts that stopped: may be late or repeated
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

StopAll(n) ==
  /\ run' = [j \in Jobs |-> [run[j] EXCEPT ![n] = None]]
  /\ wl'  = [j \in Jobs |-> [wl[j]  EXCEPT ![n] = 0]]

TakeBack(S) ==
  /\ \A j \in S : tok[j] < MaxTok
  /\ phase' = [j \in Jobs |-> IF j \in S THEN "queued" ELSE phase[j]]
  /\ loc'   = [j \in Jobs |-> IF j \in S THEN {} ELSE loc[j]]
  /\ tok'   = [j \in Jobs |-> IF j \in S THEN tok[j] + 1 ELSE tok[j]]
  /\ dl'    = [j \in Jobs |-> IF j \in S THEN Zero(Nodes) ELSE dl[j]]

Close(j) ==
  /\ phase' = [phase EXCEPT ![j] = "closed"] /\ loc' = [loc EXCEPT ![j] = {}]
  /\ dl' = [dl EXCEPT ![j] = Zero(Nodes)] /\ UNCHANGED tok

On(n) == {j \in Jobs : n \in loc[j]}
Unreported(n) == {j \in On(n) : ended[j][n] /\ [j |-> j, t |-> tok[j]] \in reps}
Current(j, n) == phase[j] = "running" /\ n \in loc[j] /\ run[j][n] = tok[j]

Track == ended' = [j \in Jobs |-> [n \in Nodes |->
  /\ phase'[j] = "running" /\ tok'[j] = tok[j]
  /\ ended[j][n] \/ (run[j][n] = tok[j] /\ run'[j][n] # tok[j])]]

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
  /\ phase[j] # "closed" /\ Close(j)
  /\ UNCHANGED <<mach, boot, open, run, wl, reps>>

Deliver(r) ==
  /\ r \in reps /\ phase[r.j] = "running" /\ tok[r.j] = r.t
  /\ Close(r.j) \/ TakeBack({r.j})
  /\ UNCHANGED <<mach, boot, open, run, wl, reps>>

Leave(n) ==
  /\ On(n) = {} /\ open' = [open EXCEPT ![n] = FALSE]
  /\ UNCHANGED <<mach, boot, phase, loc, tok, dl, run, wl, reps>>

Heartbeat(n) ==
  /\ mach[n] = "up" /\ ~boot[n] /\ open[n]
  /\ \E Crashed \in SUBSET {j \in On(n) : ~Current(j, n)}, lease \in Lease :
       /\ {j \in On(n) : ended[j][n]} \subseteq Crashed
       /\ LET has == On(n) \ Crashed IN
          /\ run' = [j \in Jobs |-> [run[j] EXCEPT ![n] = IF j \in has THEN tok[j] ELSE None]]
          /\ wl'  = [j \in Jobs |-> [wl[j]  EXCEPT ![n] = IF j \in has THEN Max(wl[j][n], lease[j]) ELSE 0]]
          /\ dl'  = [j \in Jobs |-> [dl[j]  EXCEPT ![n] = IF j \in has \cup Unreported(n) THEN Max(@, lease[j] + Margin) ELSE @]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, reps>>

Unknown(n) ==
  /\ mach[n] = "up" /\ ~boot[n] /\ ~open[n]
  /\ boot' = [boot EXCEPT ![n] = TRUE] /\ StopAll(n)
  /\ UNCHANGED <<mach, open, phase, loc, tok, dl, reps>>

Join(n) ==
  /\ mach[n] # "down" /\ boot[n]
  /\ TakeBack(On(n))
  /\ boot' = [boot EXCEPT ![n] = FALSE] /\ open' = [open EXCEPT ![n] = (mach[n] = "up")]
  /\ UNCHANGED <<mach, run, wl, reps>>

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
Ends(j, n) ==
  /\ run[j][n] # None
  /\ run' = [run EXCEPT ![j][n] = None] /\ wl' = [wl EXCEPT ![j][n] = 0]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, dl, reps>>
Report(j, n) ==
  /\ mach[n] # "down" /\ ended[j][n]
  /\ reps' = reps \cup {[j |-> j, t |-> tok[j]]}
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, dl, run, wl>>

Down(x) == IF x = 0 THEN 0 ELSE x - 1
WorkersTick ==
  /\ wl'  = [j \in Jobs |-> [n \in Nodes |-> Down(wl[j][n])]]
  /\ run' = [j \in Jobs |-> [n \in Nodes |-> IF wl[j][n] <= 1 THEN None ELSE run[j][n]]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, reps>>
Tick ==
  /\ \E j \in Jobs, n \in Nodes : dl[j][n] > 0 \/ wl[j][n] > 0
  /\ dl' = [j \in Jobs |-> [n \in Nodes |-> Down(dl[j][n])]] /\ WorkersTick
Away ==
  UNCHANGED dl /\ WorkersTick

Step ==
  \/ \E j \in Jobs, S \in SUBSET Nodes : Place(j, S)
  \/ \E j \in Jobs : Expire(j) \/ Cancel(j)
  \/ \E r \in reps : Deliver(r)
  \/ \E n \in Nodes : \/ Heartbeat(n) \/ Unknown(n) \/ Join(n) \/ Leave(n)
                      \/ OwnerReturns(n) \/ OwnerLeaves(n) \/ Crash(n) \/ Boot(n)
  \/ \E j \in Jobs, n \in Nodes : Ends(j, n) \/ Report(j, n)
  \/ Tick \/ Away
Next == Step /\ Track

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ mach \in [Nodes -> {"up", "owner", "down"}] /\ boot \in [Nodes -> BOOLEAN]
  /\ open \in [Nodes -> BOOLEAN] /\ phase \in [Jobs -> {"queued", "running", "closed"}]
  /\ loc \in [Jobs -> SUBSET Nodes] /\ tok \in [Jobs -> Tok]
  /\ dl \in [Jobs -> [Nodes -> 0..CoordLease]] /\ wl \in [Jobs -> [Nodes -> 0..WorkerLease]]
  /\ run \in [Jobs -> [Nodes -> Tok \cup {None}]] /\ reps \subseteq [j : Jobs, t : Tok]
  /\ ended \in [Jobs -> [Nodes -> BOOLEAN]]
OwnerFirst == \A n \in Nodes, j \in Jobs : mach[n] # "up" => run[j][n] = None
NoOverload == \A n \in Nodes : Cardinality({j \in Jobs : run[j][n] # None}) <= 1
OnlyWherePlaced == \A j \in Jobs, n \in Nodes :
  (phase[j] = "running" /\ run[j][n] = tok[j]) => n \in loc[j]
NoDoubleRun == MaxParts = 1 => \A j \in Jobs : Cardinality({n \in Nodes : run[j][n] # None}) <= 1
StartOnce == \A j \in Jobs, n \in Nodes : ended[j][n] => run[j][n] # tok[j]
Safety == TypeOK /\ OwnerFirst /\ NoOverload /\ OnlyWherePlaced /\ NoDoubleRun /\ StartOnce

Fair == /\ Spec /\ WF_vars(Tick /\ Track) /\ \A j \in Jobs : WF_vars(Expire(j) /\ Track)
        /\ \A r \in [j : Jobs, t : Tok] : WF_vars(Deliver(r) /\ Track)
NeverStranded == \A j \in Jobs, n \in Nodes, t \in 0..(MaxTok - 1) :
  (phase[j] = "running" /\ tok[j] = t /\ n \in loc[j] /\ run[j][n] = None)
    ~> (phase[j] # "running" \/ tok[j] # t \/ run[j][n] = t)
=============================================================================
