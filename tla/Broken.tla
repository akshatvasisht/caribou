------------------------------- MODULE Broken -------------------------------
(* Each change below removes one design rule. TLC must find a failure for each. *)
EXTENDS Caribou

\* The heartbeat renews everything placed on the machine, whether or not it is running.
RenewAll(n) ==
  /\ mach[n] = "up" /\ ~boot[n]
  /\ dl' = [j \in Jobs |-> [dl[j] EXCEPT ![n] = IF j \in On(n) THEN CoordLease ELSE @]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, run, wl, reps>>
FairRenewAll == Init /\ [][(Step \/ \E n \in Nodes : RenewAll(n)) /\ Track]_vars
                /\ WF_vars(Tick /\ Track) /\ \A j \in Jobs : WF_vars(Expire(j) /\ Track)

\* A machine is taken out of the pool with its work, which goes elsewhere while it may still run there.
LeaveBusy(n) ==
  /\ TakeBack(On(n)) /\ open' = [open EXCEPT ![n] = FALSE] /\ UNCHANGED <<mach, boot, run, wl, reps>>
SpecLeaveBusy == Init /\ [][(Step \/ \E n \in Nodes : LeaveBusy(n)) /\ Track]_vars

\* The coordinator restarts without its saved tokens.
LostTokens == /\ tok' = Zero(Jobs) /\ UNCHANGED <<mach, boot, open, phase, loc, dl, run, wl, reps>>
SpecLostTokens == Init /\ [][(Step \/ LostTokens) /\ Track]_vars

\* The worker starts new work before stopping old work.
StartFirst(n) ==
  /\ mach[n] = "up" /\ ~boot[n]
  /\ run' = [j \in Jobs |-> [run[j] EXCEPT ![n] = IF j \in On(n) /\ ~ended[j][n] THEN tok[j] ELSE @]]
  /\ wl'  = [j \in Jobs |-> [wl[j]  EXCEPT ![n] = IF j \in On(n) /\ ~ended[j][n] THEN WorkerLease ELSE @]]
  /\ dl'  = [j \in Jobs |-> [dl[j]  EXCEPT ![n] = IF j \in On(n) /\ ~ended[j][n] THEN CoordLease ELSE @]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, reps>>
SpecStartFirst == Init /\ [][(Step \/ \E n \in Nodes : StartFirst(n)) /\ Track]_vars

\* The worker starts whatever the reply lists, even an attempt that has already ended.
StartAgain(n) ==
  /\ mach[n] = "up" /\ ~boot[n]
  /\ run' = [j \in Jobs |-> [run[j] EXCEPT ![n] = IF j \in On(n) THEN tok[j] ELSE None]]
  /\ wl'  = [j \in Jobs |-> [wl[j]  EXCEPT ![n] = IF j \in On(n) THEN WorkerLease ELSE 0]]
  /\ dl'  = [j \in Jobs |-> [dl[j]  EXCEPT ![n] = IF j \in On(n) THEN CoordLease ELSE @]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, reps>>
SpecStartAgain == Init /\ [][(Step \/ \E n \in Nodes : StartAgain(n)) /\ Track]_vars

\* The worker's clock stands still while its machine sleeps. The coordinator's does not.
WorkerAsleep ==
  /\ dl' = [j \in Jobs |-> [n \in Nodes |-> Down(dl[j][n])]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, run, wl, reps>>
SpecWorkerAsleep == Init /\ [][(Step \/ WorkerAsleep) /\ Track]_vars

\* The coordinator's clock was set back, so it stands still while the workers' clocks run.
ClockSetBack ==
  /\ wl'  = [j \in Jobs |-> [n \in Nodes |-> Down(wl[j][n])]]
  /\ run' = [j \in Jobs |-> [n \in Nodes |-> IF wl[j][n] <= 1 THEN None ELSE run[j][n]]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, dl, reps>>
FairClockSetBack == Init /\ [][(Step \/ ClockSetBack) /\ Track]_vars
                    /\ WF_vars(ClockSetBack /\ Track) /\ \A j \in Jobs : WF_vars(Expire(j) /\ Track)
=============================================================================
