------------------------------- MODULE Broken -------------------------------
(* Each change below removes one design rule. TLC must find a failure for each. *)
EXTENDS Pool

\* The heartbeat renews everything placed on the machine, whether or not it is running.
RenewAll(n) ==
  /\ mach[n] = "up" /\ ~boot[n]
  /\ dl' = [j \in Jobs |-> [dl[j] EXCEPT ![n] = IF j \in On(n) THEN CoordLease ELSE @]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, run, wl, reps>>
FairRenewAll == Init /\ [][Next \/ \E n \in Nodes : RenewAll(n)]_vars
                /\ WF_vars(Tick) /\ \A j \in Jobs : WF_vars(Expire(j))

\* "Owner is back" is sent before the jobs have stopped.
EarlyOwner(n) ==
  /\ mach[n] = "up" /\ ~boot[n] /\ TakeBack(On(n)) /\ open' = [open EXCEPT ![n] = FALSE]
  /\ UNCHANGED <<mach, boot, run, wl, reps>>
SpecEarlyOwner == Init /\ [][Next \/ \E n \in Nodes : EarlyOwner(n)]_vars

\* The coordinator restarts without its saved tokens.
LostTokens == /\ tok' = Zero(Jobs) /\ UNCHANGED <<mach, boot, open, phase, loc, dl, run, wl, reps>>
SpecLostTokens == Init /\ [][Next \/ LostTokens]_vars

\* The agent starts new work before stopping old work.
StartFirst(n) ==
  /\ mach[n] = "up" /\ ~boot[n]
  /\ run' = [j \in Jobs |-> [run[j] EXCEPT ![n] = IF j \in On(n) THEN tok[j] ELSE @]]
  /\ wl'  = [j \in Jobs |-> [wl[j]  EXCEPT ![n] = IF j \in On(n) THEN WorkerLease ELSE @]]
  /\ dl'  = [j \in Jobs |-> [dl[j]  EXCEPT ![n] = IF j \in On(n) THEN CoordLease ELSE @]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, reps>>
SpecStartFirst == Init /\ [][Next \/ \E n \in Nodes : StartFirst(n)]_vars
=============================================================================
