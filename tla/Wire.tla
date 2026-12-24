-------------------------------- MODULE Wire --------------------------------
(***************************************************************************)
(* Caribou.tla with each exchange split into request, handling and reply. Any *)
(* request may be lost, handled late, or handled again long after the      *)
(* worker gave up on it. Any reply may be lost. A reply only ever answers  *)
(* the request the worker is waiting on, since each has its own connection.*)
(* When the owner returns or leaves, the worker drops what it was waiting  *)
(* for and joins again, saying which.                                      *)
(* Rules holds the design rules in force. Removing one must break safety.  *)
(***************************************************************************)
EXTENDS Caribou
CONSTANTS MaxJoin, Rules, Faults,   \* Faults: which of "crash" and "owner" can happen
          Busy                      \* the machines these happen to; the others join once

VARIABLES
  net,     \* every request ever sent: it can be handled at any later time, any number of times
  ask,     \* [Nodes -> the request this worker is waiting on, and the lease it would earn]
  ans,     \* [Nodes -> the reply on its way back]
  ready,   \* [Nodes -> attempts a reply has listed that have not been started]
  joins    \* [Nodes -> joins accepted so far]   saved by the coordinator

wire == <<net, ask, ans, ready, joins>>
NoAsk == [kind |-> "none", list |-> {}, num |-> 0, mode |-> "up", left |-> 0]
NoAns == [kind |-> "none", jobs |-> {}, lease |-> [j \in Jobs |-> ShortLease]]
WInit == /\ Init /\ net = {} /\ joins = Zero(Nodes) /\ ready = [n \in Nodes |-> {}]
         /\ ask = [n \in Nodes |-> NoAsk] /\ ans = [n \in Nodes |-> NoAns]

Running(n) == {<<j, run[j][n]>> : j \in {k \in Jobs : run[k][n] # None}}
HasEnded(a, n) == a[2] = tok[a[1]] /\ ended[a[1]][n]

(* ---- worker sends ---- *)
Send(n, kind, list, num, mode) ==
  /\ mach[n] # "down" /\ ask[n] = NoAsk
  /\ net' = net \cup {[n |-> n, kind |-> kind, list |-> list, num |-> num, mode |-> mode]}
  /\ ask' = [ask EXCEPT ![n] =
       [kind |-> kind, list |-> list, num |-> num, mode |-> mode, left |-> WorkerLease]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, dl, run, wl, reps, ans, ready, joins>>
SendRenew(n) == ~boot[n] /\ Send(n, "renew",
  Running(n) \cup ready[n] \cup {<<j, tok[j]>> : j \in Unreported(n)}, 0, "up")
\* A refused join tells the worker the current number, so it can send this at any time.
SendJoin(n) == boot[n] /\ Send(n, "join", {}, joins[n], mach[n])
GiveUp(n) ==
  /\ ask[n] # NoAsk /\ ask' = [ask EXCEPT ![n] = NoAsk] /\ ans' = [ans EXCEPT ![n] = NoAns]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, dl, run, wl, reps, net, ready, joins>>

(* ---- coordinator handles ---- *)
Reply(m, r) ==     \* reaches the worker only if it is still waiting on this request
  LET waiting == /\ ask[m.n].kind = m.kind /\ ask[m.n].list = m.list /\ ask[m.n].num = m.num
                 /\ ask[m.n].mode = m.mode
                 /\ ans[m.n] = NoAns
  IN ans' = ans \/ (waiting /\ ans' = [ans EXCEPT ![m.n] = r])
HandleRenew(m) ==
  /\ m.kind = "renew"
  /\ \E lease \in Lease :
     /\ dl' = [j \in Jobs |-> [dl[j] EXCEPT ![m.n] =
          IF j \in On(m.n) /\ <<j, tok[j]>> \in m.list
          THEN (IF "never shorter" \in Rules THEN Max(@, lease[j] + Margin) ELSE lease[j] + Margin) ELSE @]]
     /\ Reply(m, [kind |-> "jobs", jobs |-> {<<j, tok[j]>> : j \in On(m.n)}, lease |-> lease])
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, run, wl, reps, net, ask, ready, joins>>
HandleJoin(m) ==
  /\ m.kind = "join" /\ joins[m.n] < (IF m.n \in Busy THEN MaxJoin ELSE 1)
  /\ "numbered" \in Rules => m.num = joins[m.n]
  /\ TakeBack(On(m.n)) /\ joins' = [joins EXCEPT ![m.n] = @ + 1]
  /\ open' = [open EXCEPT ![m.n] = (m.mode = "up")]
  /\ Reply(m, [NoAns EXCEPT !.kind = "joined"])
  /\ UNCHANGED <<mach, boot, run, wl, reps, net, ask, ready>>

(* ---- worker receives ---- *)
ReceiveJobs(n) ==
  /\ ans[n].kind = "jobs"
  /\ LET listed == ans[n].jobs
         may    == {a \in listed : "ended" \in Rules => ~HasEnded(a, n)}
         start  == IF "listed" \in Rules THEN may \cap ready[n] ELSE may
         waited == IF "from send" \in Rules THEN WorkerLease - ask[n].left ELSE 0
         left(j) == Max(ans[n].lease[j] - waited, 0)
         next(j) == IF <<j, run[j][n]>> \in listed THEN run[j][n]
                    ELSE IF left(j) > 0 /\ \E t \in Tok : <<j, t>> \in start
                         THEN CHOOSE t \in Tok : <<j, t>> \in start ELSE None
         lease(j) == IF <<j, run[j][n]>> \in listed THEN Max(wl[j][n], left(j)) ELSE left(j)
     IN /\ run' = [j \in Jobs |-> [run[j] EXCEPT ![n] = next(j)]]
        /\ wl' = [j \in Jobs |-> [wl[j] EXCEPT ![n] = IF next(j) = None THEN 0 ELSE lease(j)]]
        /\ ready' = [ready EXCEPT ![n] = {a \in may : next(a[1]) # a[2]}]
  /\ ask' = [ask EXCEPT ![n] = NoAsk] /\ ans' = [ans EXCEPT ![n] = NoAns]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, dl, reps, net, joins>>
ReceiveJoined(n) ==
  /\ ans[n].kind = "joined" /\ boot' = [boot EXCEPT ![n] = FALSE]
  /\ ask' = [ask EXCEPT ![n] = NoAsk] /\ ans' = [ans EXCEPT ![n] = NoAns]
  /\ UNCHANGED <<mach, open, phase, loc, tok, dl, run, wl, reps, net, ready, joins>>

(* ---- everything else, as in Caribou ---- *)
Forget(n) == /\ UNCHANGED <<net, joins>> /\ ready' = [ready EXCEPT ![n] = {}]
             /\ ask' = [ask EXCEPT ![n] = NoAsk] /\ ans' = [ans EXCEPT ![n] = NoAns]
WCrash(n) == Crash(n) /\ Forget(n)
WOwnerReturns(n) ==
  /\ mach[n] = "up" /\ mach' = [mach EXCEPT ![n] = "owner"] /\ boot' = [boot EXCEPT ![n] = TRUE]
  /\ IF "stopped first" \in Rules THEN StopAll(n) ELSE UNCHANGED <<run, wl>>
  /\ UNCHANGED <<open, phase, loc, tok, dl, reps>> /\ Forget(n)
WOwnerLeaves(n) == OwnerLeaves(n) /\ Forget(n)
WTick ==           \* a worker stops waiting once the lease it would earn has run out
  /\ Tick /\ UNCHANGED <<net, ready, joins>>
  /\ LET over(n) == "from send" \in Rules /\ ask[n].left <= 1 IN
     /\ ask' = [n \in Nodes |-> IF ask[n] = NoAsk \/ over(n) THEN NoAsk
                ELSE [ask[n] EXCEPT !.left = Down(@)]]
     /\ ans' = [n \in Nodes |-> IF over(n) THEN NoAns ELSE ans[n]]
WStep ==
  \/ \E n \in Nodes : \/ SendRenew(n) \/ SendJoin(n) \/ GiveUp(n)
                      \/ ReceiveJobs(n) \/ ReceiveJoined(n)
                      \/ ("crash" \in Faults /\ n \in Busy /\ WCrash(n))
                      \/ ("owner" \in Faults /\ n \in Busy /\ (WOwnerReturns(n) \/ WOwnerLeaves(n)))
                      \/ (Boot(n) /\ UNCHANGED wire)
  \/ \E m \in net : HandleRenew(m) \/ HandleJoin(m)
  \/ /\ UNCHANGED wire
     /\ \/ \E j \in Jobs, S \in SUBSET Nodes : Place(j, S)
        \/ \E j \in Jobs : Expire(j) \/ Cancel(j)
        \/ \E r \in reps : Deliver(r)
        \/ \E j \in Jobs, n \in Nodes : ProcessDies(j, n) \/ Finish(j, n)
  \/ WTick
WSpec == WInit /\ [][WStep /\ Track]_<<vars, wire>>
=============================================================================
