------------------------------- MODULE Broken -------------------------------
EXTENDS Caribou

RenewAll(n) ==
  /\ mach[n] = "up" /\ ~boot[n]
  /\ dl' = [j \in Jobs |-> [dl[j] EXCEPT ![n] = IF j \in On(n) THEN CoordLease ELSE @]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, run, wl, reps>>
FairRenewAll == Init /\ [][(Step \/ \E n \in Nodes : RenewAll(n)) /\ Track]_vars
                /\ WF_vars(Tick /\ Track) /\ \A j \in Jobs : WF_vars(Expire(j) /\ Track)

LeaveBusy(n) ==
  /\ TakeBack(On(n)) /\ open' = [open EXCEPT ![n] = FALSE] /\ UNCHANGED <<mach, boot, run, wl, reps>>
SpecLeaveBusy == Init /\ [][(Step \/ \E n \in Nodes : LeaveBusy(n)) /\ Track]_vars

LostTokens == /\ tok' = Zero(Jobs) /\ UNCHANGED <<mach, boot, open, phase, loc, dl, run, wl, reps>>
SpecLostTokens == Init /\ [][(Step \/ LostTokens) /\ Track]_vars

StartFirst(n) ==
  /\ mach[n] = "up" /\ ~boot[n]
  /\ run' = [j \in Jobs |-> [run[j] EXCEPT ![n] = IF j \in On(n) /\ ~ended[j][n] THEN tok[j] ELSE @]]
  /\ wl'  = [j \in Jobs |-> [wl[j]  EXCEPT ![n] = IF j \in On(n) /\ ~ended[j][n] THEN WorkerLease ELSE @]]
  /\ dl'  = [j \in Jobs |-> [dl[j]  EXCEPT ![n] = IF j \in On(n) /\ ~ended[j][n] THEN CoordLease ELSE @]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, reps>>
SpecStartFirst == Init /\ [][(Step \/ \E n \in Nodes : StartFirst(n)) /\ Track]_vars

ReportEarly(j, n) ==
  /\ run[j][n] = tok[j] /\ reps' = reps \cup {[j |-> j, t |-> tok[j]]}
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, dl, run, wl>>
SpecReportEarly == Init /\ [][(Step \/ \E j \in Jobs, n \in Nodes : ReportEarly(j, n)) /\ Track]_vars

WorkerAsleep ==
  /\ dl' = [j \in Jobs |-> [n \in Nodes |-> Down(dl[j][n])]]
  /\ UNCHANGED <<mach, boot, open, phase, loc, tok, run, wl, reps>>
SpecWorkerAsleep == Init /\ [][(Step \/ WorkerAsleep) /\ Track]_vars

FairNoTime == Spec /\ WF_vars(Away /\ Track) /\ \A j \in Jobs : WF_vars(Expire(j) /\ Track)
=============================================================================
