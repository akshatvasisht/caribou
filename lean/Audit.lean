import Lean
import Kernel
import Perf
import Config
import Order

/-! # Build gate: approved axioms only, and scenarios showing the theorems are about something -/

-- Checks EVERY declaration in the project, so a new theorem cannot be left off a list.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ours := [`Kernel, `Perf, `Order, `Config]
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if ours.contains m then
      for name in d.constNames do
        n := n + 1
        for ax in ← liftCoreM (collectAxioms name) do
          unless ok.contains ax do throwError "{name} depends on unapproved axiom {ax}"
  if n = 0 then throwError "audit found nothing to check"

namespace Scenario
open Caribou

-- Two resource kinds here: memory, and `local`.
def r (mem loc : Nat) : Res (Fin 2) := fun i => if i = 0 then mem else loc
def owned (n mem : Nat) : Event (Fin 2) := .join ⟨n, r mem 9, .up⟩
def rented (n mem : Nat) : Event (Fin 2) := .join ⟨n, r mem 0, .up⟩
def job (j mem loc : Nat) : Event (Fin 2) := .submit ⟨j, r mem 0, r 1 loc, 0⟩
def run (es : List (Event (Fin 2))) : State (Fin 2) := es.foldl (step 100) State.empty
def running (s : State (Fin 2)) := s.alloc.map fun a => (a.spec.id, a.parts.map (·.node))
def waiting (s : State (Fin 2)) := s.queue.map fun q => (q.id, q.attempts)

def split7 : Event (Fin 2) := .place 7 [(1, r 4 1), (2, r 4 1)]

-- A job too big for either machine runs across both.
example : running (run [owned 1 4, owned 2 4, job 7 8 1, split7]) = [(7, [1, 2])] := by decide
-- An undersized split is refused.
example : running (run [owned 1 4, owned 2 4, job 7 8 1, .place 7 [(1, r 4 1), (2, r 3 1)]]) = [] := by
  decide
-- An empty split is refused.
example : running (run [owned 1 4, job 7 0 0, .place 7 []]) = [] := by decide
-- Losing one machine takes the whole job back, with its size intact, so it can be placed again.
example : running (run [owned 1 4, owned 2 4, job 7 8 1, split7, owned 2 4, split7])
    = [(7, [1, 2])] := by decide
-- One silent machine is enough to expire the job, even while the other keeps reporting.
example : waiting (run [owned 1 4, owned 2 4, job 7 8 1, split7, .tick 60, .renew 1 [(7, 0)],
    .tick 100]) = [(7, 1)] := by decide
-- A fast reboot requeues at once.
example : waiting (run [owned 1 4, job 7 4 1, .place 7 [(1, r 4 1)], owned 1 4]) = [(7, 1)] := by decide
-- A machine with work cannot leave, and one without can.
example : (run [owned 1 4, owned 2 4, job 7 4 1, .place 7 [(1, r 4 1)], .leave 1, .leave 2]).nodes.map (·.id)
    = [1] := by decide
-- A local-only job is refused on a rented machine, alone or as part of a split.
example : running (run [rented 1 9, job 7 8 1, .place 7 [(1, r 8 0)], .place 7 [(1, r 8 1)]]) = [] := by
  decide
example : running (run [owned 1 4, rented 2 9, job 7 8 1, .place 7 [(1, r 4 1), (2, r 4 0)]]) = [] := by
  decide
-- A job with rent permission is accepted there.
example : running (run [rented 1 9, job 7 8 0, .place 7 [(1, r 8 0)]]) = [(7, [1])] := by decide
-- Failure requeues, cancel closes, and neither can be undone by a late completion.
example : waiting (run [owned 1 4, job 7 4 1, .place 7 [(1, r 4 1)], .fail 7 0, .complete 7 0])
    = [(7, 1)] := by decide
-- A closed job's number is not taken again.
example : (run [owned 1 4, job 7 4 1, .place 7 [(1, r 4 1)], .cancel 7, .complete 7 0, job 7 4 1, job 3 4 1]).ids
    = [] := by decide

/-! Filling. Three kinds here: cores, GPU memory, `local`. -/
def c (cores gpu : Nat) : Res (Fin 3) := fun i => if i = 0 then cores else if i = 1 then gpu else 0
def machine (n cores gpu : Nat) : Event (Fin 3) := .join ⟨n, c cores gpu, .up⟩
def work (j cores : Nat) : Event (Fin 3) := .submit ⟨j, c cores 0, fun _ => 0, 0⟩
def after (es : List (Event (Fin 3))) : State (Fin 3) := es.foldl (step 100) State.empty
def ask (j : Nat) (who := 0) (since := 0) (submitted := 1000) (only : Option (List Nat) := none)
    (runs : List (Nat × List Nat) := []) (failed : List Nat := []) (lost := false)
    (erred : List Nat := []) : Ask :=
  ⟨j, who, since, submitted, only, failed.map (⟨·, 100, lost⟩), erred, runs⟩
/-- Placed jobs whose submitters alone matter. -/
def of (who : List Nat) : List Going := who.map (⟨99, ·, 0, []⟩)
def idle (n : Nat) : Seen := ⟨n, 0, 0, none, none⟩
def facts (asks : List Ask) (seen := [idle 1, idle 2]) (now := 1000) (going : List Going := [])
    (trouble : List (Nat × Nat × Nat) := []) : Facts (Fin 3) :=
  { asks, going, seen, trouble, cores := 0, gpu := 1, ram := 2, now, step := 10
    silence := 60, leastDisk := 5, patience := 100, pause := 10, tooMany := 100, mostLost := 5
    rest := 500 }
def placed (f : Facts (Fin 3)) (es : List (Event (Fin 3))) :=
  (fill 100 f (after es)).1.alloc.reverse.map fun a => (a.spec.id, a.parts.map (·.node))
def two := [machine 1 4 0, machine 2 4 0]

-- A job books what it was given, else what it used before, up to what one machine has, else the least. It
-- may not take memory from one machine and cores from another.
def books (gave : Fin 3 → Option Nat) (learned : Res (Fin 3)) (only : Option (List Nat) := none) :=
  List.ofFn (book 1 0 ⟨gave, c 1 2, learned, c 1 0, only⟩ [⟨1, c 16 16, .up⟩, ⟨2, c 4 64, .up⟩, ⟨3, c 2 8, .up⟩])
#guard books (fun _ => none) (c 0 0) = [1, 2, 0]
#guard books (fun _ => none) (c 3 30) = [3, 30, 0]
#guard books (fun _ => none) (c 16 12) = [16, 12, 0]
#guard books (fun _ => none) (c 16 18) = [4, 18, 0]
#guard books (fun _ => none) (c 16 18) (only := some [3]) = [2, 8, 0]
#guard books (fun i => if i = 0 then some 9 else none) (c 1 99) = [9, 16, 0]
#guard books (fun i => if i = 1 then some 1 else none) (c 3 30) = [3, 1, 0]

-- One submitter with many jobs does not block another, and a tie goes to who has waited longest.
#guard (inTurn (facts [ask 1, ask 2, ask 3 1, ask 4 1])).map (·.2.job) = [1, 3, 2, 4]
#guard (inTurn (facts [ask 1, ask 2, ask 3 1] (going := of [0]))).map (·.2.job) = [3, 1, 2]
#guard (inTurn (facts [ask 1 0 9, ask 2 1 5])).map (·.2.job) = [2, 1]
-- A submitter's own jobs go shortest first, by the machine where they are fastest, and new ones before
-- those. Another submitter's turn does not move.
def long (j time : Nat) (who := 0) := ask j who (runs := [(1, []), (2, [1, time, 9999])])
#guard (inTurn (facts [long 1 9, long 2 7, ask 3, long 4 1, long 5 900 1])).map (·.2.job) = [3, 5, 4, 2, 1]
-- A smaller job uses what an older one cannot, until the older one is overdue.
#guard placed (facts [ask 2, ask 3]) [machine 1 4 0, work 1 1, .place 1 [(1, c 1 0)], work 2 4, work 3 1]
    = [(1, [1]), (3, [1])]
#guard placed (facts [ask 2 (submitted := 300), ask 3])
    [machine 1 4 0, work 1 1, .place 1 [(1, c 1 0)], work 2 4, work 3 1] = [(1, [1])]
-- Only one machine is kept clear.
#guard placed (facts [ask 2 (submitted := 300), ask 3])
    ([machine 1 4 0, work 1 1, .place 1 [(1, c 1 0)], machine 2 2 0, work 2 4, work 3 1])
    = [(1, [1]), (3, [2])]
-- Jobs arriving together spread out. The least busy comes first, and close loads count as equal.
#guard placed (facts [ask 1, ask 2]) (two ++ [work 1 1, work 2 1]) = [(1, [2]), (2, [1])]
#guard placed (facts [ask 1] [⟨2, 0, 50, none, none⟩, ⟨1, 0, 9, none, none⟩]) (two ++ [work 1 1]) = [(1, [1])]
-- A machine with too little room right now is passed over.
#guard placed (facts [ask 1] [⟨2, 0, 0, some 0, none⟩, ⟨1, 0, 90, some 1, some 5⟩])
    ([.join ⟨1, fun _ => 4, .up⟩, .join ⟨2, fun _ => 4, .up⟩, .submit ⟨1, fun _ => 1, fun _ => 0, 0⟩])
    = [(1, [1])]
#guard placed (facts [ask 1] [⟨2, 0, 0, some 9, some 4⟩, ⟨1, 0, 90, some 9, some 5⟩]) (two ++ [work 1 1])
    = [(1, [1])]
-- So is one that has gone quiet, or has not been heard from at all.
#guard placed (facts [ask 1] [⟨2, 61, 0, none, none⟩, ⟨1, 60, 90, none, none⟩]) (two ++ [work 1 1])
    = [(1, [1])]
#guard placed (facts [ask 1] []) (two ++ [work 1 1]) = []
-- A GPU machine comes last for a job that needs none, but is used.
#guard placed (facts [ask 1, ask 2]) [machine 1 4 0, machine 2 4 8, work 1 4, work 2 4]
    = [(1, [1]), (2, [2])]
-- A job goes only to the machines it may use, even if another is less busy.
#guard placed (facts [ask 1 (only := some [1]), ask 2 (only := some [1])]) (two ++ [work 1 4, work 2 4])
    = [(1, [1])]
#guard placed (facts [ask 1 (only := some [1, 3])] [⟨1, 0, 50, none, none⟩, idle 2, ⟨3, 0, 90, none, none⟩])
    (two ++ [machine 3 4 0, work 1 4]) = [(1, [1])]
#guard placed (facts [ask 1 (only := some [])]) (two ++ [work 1 4]) = []
/-- Why each job still waits after filling. -/
def told (f : Facts (Fin 3)) (es : List (Event (Fin 3))) :=
  let (s, goals) := fill 100 f (after es)
  reasons f s goals
#guard told (facts [ask 1 (only := some [1]), ask 2, ask 4 (failed := [1])] (now := 109))
    [machine 1 1 0, machine 2 4 0, work 1 2, work 2 5, work 4 2] = [(1, .tooBig), (2, .tooBig), (4, .pausing)]
#guard told (facts [ask 2 (submitted := 300), ask 3])
    [machine 2 4 0, work 1 4, .place 1 [(2, c 4 0)], work 2 2, work 3 2] = [(2, .next 2), (3, .room)]
-- Past runs decide.
def past (a b : List Nat) := facts [ask 1 (runs := [(2, a), (1, b)])]
#guard placed (past [10] [4]) (two ++ [work 1 1]) = [(1, [1])]
#guard placed (past [5, 10, 30] [4, 7, 90]) (two ++ [work 1 1]) = [(1, [1])]
-- A machine never tried comes first among the least busy, but not ahead of them. One where the
-- command was tried and never finished comes after one where it did.
def only2 := [(2, [10])]
#guard placed (facts [ask 1 (runs := only2)]) (two ++ [work 1 1]) = [(1, [1])]
#guard placed (facts [ask 1 (runs := only2)] [⟨1, 0, 50, none, none⟩, idle 2]) (two ++ [work 1 1]) = [(1, [2])]
#guard placed (past [] [4]) (two ++ [work 1 1]) = [(1, [1])]
#guard placed (past [] []) (two ++ [work 1 1]) = [(1, [2])]

-- Job 0 is on machine 1, which is faster for the rest, and machine 2 is free. A job waits for machine 1
-- only if it should finish sooner there.
def twice := ask 1 (runs := [(1, [1000]), (2, [2000])])
def busy (first cores ran : Nat) (usual : List Nat) (asks : List Ask) :=
  (facts asks (going := [⟨0, 0, 1000 - ran, usual⟩]),
    two ++ [work 0 first, .place 0 [(1, c first 0)], work 1 cores, work 2 cores])
def behind (ran : Nat) (usual : List Nat) (asks := [twice]) (first := 4) (cores := 1) : List (Nat × Nat) :=
  let (f, es) := busy first cores ran usual asks
  (told f es).filterMap fun
    | (j, .behind n) => some (j, n)
    | _ => none
#guard behind 0 [900] = [(1, 1)]
#guard behind 0 [1000] = []
#guard behind 900 [100, 1500, 9000] = []
#guard behind 900 [1400, 1500, 1600] = [(1, 1)]
-- One that has outlasted every past run may take as long again. With no past runs nobody can say.
#guard behind 600 [100] = [(1, 1)]
#guard behind 1000 [100] = []
#guard behind 500 [] = []
-- A job that needs the whole machine waits for all of it.
#guard behind 0 [1000] [ask 1 (runs := [(1, [1000]), (2, [1500])])] (first := 1) (cores := 4) = []
-- What is running counts even where there is still room.
#guard placed (busy 2 1 0 [1000] [ask 1 (runs := [(1, [1000]), (2, [1400])])]).1
    (busy 2 1 0 [1000] []).2 = [(0, [1]), (1, [2])]
-- A job about to end on another machine gives back no room on this one.
#guard (plan (facts [ask 2 (runs := [(1, [1000]), (2, [1500])])]
    (going := [⟨0, 0, 1000, [1000]⟩, ⟨1, 0, 1000, [10]⟩])) none
    (after (two ++ [work 0 1, .place 0 [(1, c 1 0)], work 1 1, .place 1 [(2, c 1 0)], work 2 4]))).map
    (fun g => (g.node, g.done)) = [(2, 1510)]
-- Jobs already planned for a machine count, by how much of it they take.
def fast (j : Nat) := ask j (runs := [(1, [100]), (2, [300])])
#guard behind 0 [100] [fast 1, fast 2] = [(1, 1), (2, 1)]
#guard placed (busy 4 4 0 [100] [fast 1, fast 2]).1 (busy 4 4 0 [100] []).2 = [(0, [1]), (2, [2])]
#guard spread (facts []) ⟨1, c 4 8, .up⟩ (c 2 8) 100 = 100
#guard spread (facts []) ⟨1, fun _ => 4, .up⟩ (fun i => if i = 2 then 4 else 1) 100 = 100
-- An overdue job does not wait, nor does one that never ran or never finished on the free machine.
#guard behind 0 [10] [ask 1 (submitted := 300) (runs := [(1, [100]), (2, [900])])] = []
#guard behind 0 [10] [ask 1 (runs := [(1, [100])])] = []
#guard behind 0 [10] [ask 1 (runs := [(1, [100]), (2, [])])] = []
-- Nor does any job wait for a machine where it never finished, or one it may not use.
#guard behind 0 [10] [ask 1 (runs := [(1, []), (2, [900])])] = []
#guard behind 0 [10] [ask 1 (only := some [2]) (runs := [(1, [100]), (2, [900])])] = []
-- Machines are chosen longest job first, whatever order the jobs start in.
#guard (plan (facts [fast 1, fast 2, ask 3 (runs := [(1, [1000]), (2, [2000])])]) none
    (after (two ++ [work 1 4, work 2 4, work 3 4]))).map (fun g => (g.job, g.node, g.done))
    = [(3, 1, 1000), (1, 2, 300), (2, 2, 600)]
-- A job uses room nobody planned to use yet, if it finishes there no later than planned.
def spare (slow : Nat) := placed (facts [ask 2 (runs := [(1, [9000]), (2, [2000])]),
      ask 3 (runs := [(1, [300]), (2, [slow])])]
    (going := [⟨0, 0, 1000, [600]⟩, ⟨1, 0, 1000, [1000]⟩]))
    (two ++ [work 0 4, .place 0 [(1, c 4 0)], work 1 2, .place 1 [(2, c 2 0)], work 2 4, work 3 1])
#guard spare 900 = [(0, [1]), (1, [2]), (3, [2])]
#guard spare 901 = [(0, [1]), (1, [2])]
-- With no room anywhere, that is the reason given.
#guard told (facts [twice] (going := [⟨0, 0, 1000, [9]⟩])) [machine 1 4 0, work 0 4, .place 0 [(1, c 4 0)], work 1 1]
    = [(1, .room)]

-- A job goes elsewhere after a failure, waiting for room there, but not for a machine that has none
-- to give. With nowhere else to go it runs where it failed.
def failedOn (l : List Nat) (now := 1000) := facts [ask 1 (failed := l)] (now := now)
#guard placed (failedOn [2]) (two ++ [work 1 1]) = [(1, [1])]
#guard placed (failedOn [2]) ([machine 1 4 0, work 0 4, .place 0 [(1, c 4 0)], machine 2 4 0, work 1 1]) = [(0, [1])]
#guard placed (facts [ask 1 (failed := [2])] [⟨1, 0, 0, none, some 0⟩, idle 2]) (two ++ [work 1 1]) = [(1, [2])]
#guard placed (failedOn [2, 1]) (two ++ [work 1 1]) = [(1, [2])]
#guard placed (failedOn [2]) [machine 2 4 0, work 1 1] = [(1, [2])]
-- Code that exited with an error on one machine is run on another next, at once.
#guard placed (facts [ask 1 (erred := [2])] (now := 100)) (two ++ [work 1 1]) = [(1, [1])]
#guard placed (facts [ask 1 (erred := [2, 1])]) (two ++ [work 1 1]) = [(1, [2])]
-- The first wait is 10 from the failure at 100, the second 20, and none is over 640.
#guard placed (failedOn [2] 109) (two ++ [work 1 1]) = []
#guard placed (failedOn [2] 110) (two ++ [work 1 1]) = [(1, [1])]
#guard placed (failedOn [2, 2] 119) (two ++ [work 1 1]) = []
#guard placed (failedOn (.replicate 50 2) 740) (two ++ [work 1 1]) = [(1, [1])]
-- A job given up holds nothing.
def strict (asks : List Ask) := { facts asks with tooMany := 3 }
#guard placed (strict [ask 1 (submitted := 300) (failed := [1, 1, 1]), ask 2]) [machine 1 4 0, work 1 1, work 2 1]
    = [(2, [1])]
-- No machine is promised that has gone quiet.
#guard promise (facts [ask 1 (submitted := 300)] [idle 1, ⟨2, 61, 0, none, none⟩]) (after (two ++ [work 1 1]))
    = some (1, 1)
-- An overdue job that is waiting to try again keeps no machine from others, and is not promised a
-- machine it would avoid.
#guard promise (facts [ask 1 (submitted := 0) (failed := [2])] (now := 109)) (after (two ++ [work 1 1])) = none
#guard promise (facts [ask 1 (submitted := 300) (failed := [2])]) (after (two ++ [work 1 1])) = some (1, 1)
-- A machine where three jobs in a row could not run is avoided until 500 after the last.
def bad (jobs now : Nat) :=
  { facts [ask 1] (now := now) (trouble := [(2, jobs, 1000)]) with tooMany := 3 }
#guard placed (bad 3 1499) (two ++ [work 1 1]) = [(1, [1])]
#guard placed (bad 3 1500) (two ++ [work 1 1]) = [(1, [2])]
#guard placed (bad 2 1499) (two ++ [work 1 1]) = [(1, [2])]
#guard placed (bad 3 1499) [machine 2 4 0, work 1 1] = [(1, [2])]

end Scenario
