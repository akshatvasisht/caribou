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
def owned (n mem : Nat) : Event (Fin 2) := .join ⟨n, r mem 9, .up, 1⟩
def job (j mem loc : Nat) : Event (Fin 2) := .submit ⟨j, r mem 0, r 1 loc, 0⟩
def run (es : List (Event (Fin 2))) : State (Fin 2) := es.foldl (step fun _ => 100) State.empty
def running (s : State (Fin 2)) := s.alloc.map fun a => (a.spec.id, a.parts.map (·.node))
def waiting (s : State (Fin 2)) := s.queue.map fun q => (q.id, q.attempts)

def split7 : Event (Fin 2) := .place 7 [(1, r 4 1), (2, r 4 1)]

-- A job too big for either machine runs across both.
example : running (run [owned 1 4, owned 2 4, job 7 8 1, split7]) = [(7, [1, 2])] := by decide
-- A machine with work cannot leave, and one without can.
example : (run [owned 1 4, owned 2 4, job 7 4 1, .place 7 [(1, r 4 1)], .leave 1, .leave 2]).nodes.map (·.id)
    = [1] := by decide
-- A lease that has not run out keeps its job.
example : waiting (run [owned 1 4, job 7 4 1, .place 7 [(1, r 4 1)], .tick 99]) = [] := by decide
-- Time in which the coordinator was away does not count, and the rest of the lease does.
example : let s := run [owned 1 4, job 7 4 1, .place 7 [(1, r 4 1)], .tick 50, .away 500]
    waiting (doTick s 549) = [] ∧ waiting (doTick s 550) = [(7, 1)] := by decide
-- Failure requeues, cancel closes, and neither can be undone by a late completion.
example : waiting (run [owned 1 4, job 7 4 1, .place 7 [(1, r 4 1)], .fail 7 0, .complete 7 0])
    = [(7, 1)] := by decide

/-! Filling. Three kinds here: cores, GPU memory, `local`. -/
def c (cores gpu : Nat) : Res (Fin 3) := fun i => if i = 0 then cores else if i = 1 then gpu else 0
def machine (n cores gpu : Nat) : Event (Fin 3) := .join ⟨n, c cores gpu, .up, 1⟩
def work (j cores : Nat) : Event (Fin 3) := .submit ⟨j, c cores 0, fun _ => 0, 0⟩
def after (es : List (Event (Fin 3))) : State (Fin 3) := es.foldl (step fun _ => 100) State.empty
def ask (j : Nat) (who := 0) (submitted := 1000) (only : Option (List Nat) := none)
    (runs : List (Nat × List Nat) := []) (failed : List Nat := []) (lost := false)
    (erred : List Nat := []) : Ask :=
  ⟨j, who, submitted, only, failed.map (⟨·, 100, lost⟩), erred, runs⟩
/-- Placed jobs whose submitters alone matter. -/
def of (who : List Nat) : List Going := who.map (⟨99, ·, 0, []⟩)
def idle (n : Nat) : Seen := ⟨n, 0, 0, none, none⟩
def facts (asks : List Ask) (seen := [idle 1, idle 2]) (now := 1000) (going : List Going := [])
    (trouble : List (Nat × Nat × Nat) := []) (drained : List Nat := []) : Facts (Fin 3) :=
  { asks, going, seen, trouble, drained, cores := 0, gpu := 1, ram := 2, now, step := 10
    silence := 60, leastDisk := 5, patience := 100, pause := 10, tooMany := 100, mostLost := 5
    rest := 500 }
def placed (f : Facts (Fin 3)) (es : List (Event (Fin 3))) :=
  (fill (fun _ => 100) f (after es)).1.alloc.reverse.map fun a => (a.spec.id, a.parts.map (·.node))
def two := [machine 1 4 0, machine 2 4 0]

-- A job books what it used before, up to what one machine has. It may not take memory from one machine and
-- cores from another.
def books (learned : Res (Fin 3)) :=
  List.ofFn (book 1 0 ⟨fun _ => none, c 1 2, learned, c 1 0, none⟩ [⟨1, c 16 16, .up, 1⟩, ⟨2, c 4 64, .up, 1⟩])
#guard books (c 3 30) = [3, 30, 0]
#guard books (c 16 12) = [16, 12, 0]
#guard books (c 16 18) = [4, 18, 0]

-- A job is refused only if no machine that it may use could ever run it. The named one may be out of the pool.
def wants (cores : Nat) : Wish (Fin 3) := ⟨fun i => if i = 0 then some cores else none, c 1 0, c 0 0, c 1 0, none⟩
def small : List (Node (Fin 3)) := [⟨1, c 2 0, .up, 1⟩, ⟨2, c 4 0, .ownerBusy, 1⟩]
#guard refused (wants 5) none small
#guard refused (wants 4) (some 1) small
#guard !refused (wants 4) none small
#guard !refused (wants 5) (some 3) small
#guard !refused (wants 5) none []

-- One submitter with many jobs does not block another.
#guard (inTurn (facts [ask 1, ask 2, ask 3 1, ask 4 1])).map (·.2.job) = [1, 3, 2, 4]
#guard (inTurn (facts [ask 1, ask 2, ask 3, ask 4 1, ask 5 1])).map (·.2.job) = [1, 4, 2, 5, 3]
#guard (inTurn (facts [ask 1, ask 2, ask 3 1] (going := of [0]))).map (·.2.job) = [3, 1, 2]
-- In one turn the shortest goes first, by the machine where it is fastest, and new commands before those.
-- Another submitter's turn does not move.
#guard usual (ask 1 (runs := [(1, [9]), (2, [5])])) = 5
def long (j time : Nat) (who := 0) (submitted := 990) :=
  ask j who submitted (runs := [(1, []), (2, [1, time, 9999])])
#guard (inTurn (facts [long 1 9, long 2 7, ask 3 (submitted := 990), long 4 2, long 5 900 1])).map (·.2.job)
    = [3, 5, 4, 2, 1]
-- One that has waited long goes before a shorter one that has not.
#guard (inTurn (facts [long 1 9 (submitted := 900), long 2 2 1])).map (·.2.job) = [1, 2]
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
#guard placed (facts [ask 1] [⟨2, 0, 9, none, none⟩, ⟨1, 0, 1, none, none⟩]) (two ++ [work 1 1]) = [(1, [2])]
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
  let (s, goals) := fill (fun _ => 100) f (after es)
  reasons f s goals
#guard told (facts [ask 1 (only := some [1]), ask 2, ask 4 (failed := [1])] (now := 109))
    [machine 1 1 0, machine 2 4 0, work 1 2, work 2 5, work 4 2] = [(1, .tooBig), (2, .tooBig), (4, .pausing)]
#guard told (facts [ask 2 (submitted := 300), ask 3])
    [machine 2 4 0, work 1 4, .place 1 [(2, c 4 0)], work 2 2, work 3 2] = [(2, .next 2), (3, .room)]
-- Jobs that start together do not count on the same free memory.
def uses (cores ram : Nat) : Res (Fin 3) := fun i => [cores, 0, ram].getD i 0
def eight (j : Nat) : Event (Fin 3) := .submit ⟨j, uses 1 8, fun _ => 0, 0⟩
def big (n : Nat) (mode := Mode.up) : Event (Fin 3) := .join ⟨n, uses 4 64, mode, 1⟩
#guard placed (facts [ask 1, ask 2] [⟨1, 0, 0, some 10, none⟩]) [.join ⟨1, uses 4 64, .up, 1⟩, eight 1, eight 2]
    = [(1, [1])]
-- One that no machine takes now is told what is wrong with each that is big enough.
#guard told (facts [ask 1] [⟨1, 61, 0, none, none⟩, ⟨2, 0, 0, none, some 4⟩, ⟨3, 0, 0, some 7, none⟩, idle 4, idle 5])
    [big 1, big 2, big 3, big 4 .ownerBusy, .join ⟨5, uses 4 7, .up, 1⟩, eight 1]
    = [(1, .shut [(4, .owner), (3, .memory), (2, .disk), (1, .silent)])]
#guard told (facts [ask 1, ask 2] [⟨1, 61, 0, none, none⟩, idle 2]) (two ++ [work 1 4, work 2 1]) = [(2, .room)]
-- A drained machine keeps the job it has and gets no other, nor is it promised to one.
#guard told (facts [ask 1 (submitted := 300)] (drained := [1])) [big 1 .ownerBusy, eight 1] = [(1, .shut [(1, .drained)])]
#guard placed (facts [ask 1, ask 2] (drained := [1])) [big 1, big 2, eight 0, .place 0 [(1, uses 1 8)], eight 1, eight 2]
    = [(0, [1]), (1, [2]), (2, [2])]
-- Just enough is enough.
#guard placed (facts [ask 1] [⟨1, 0, 0, some 8, some 5⟩]) [big 1, eight 1] = [(1, [1])]
-- Past runs decide, even for an overdue job, which has no plan.
def past (a b : List Nat) := facts [ask 1 (submitted := 300) (runs := [(2, a), (1, b)])]
#guard placed (past [10] [4]) (two ++ [work 1 1]) = [(1, [1])]
#guard placed (past [5, 10, 30] [6, 7, 90]) (two ++ [work 1 1]) = [(1, [1])]
-- Where a command never ran, the speed of the machines decides, but not against its own runs. One where it
-- was tried and never finished comes after one where it did.
def rated (x y : Nat) (runs : List (Nat × List Nat)) (busy := 0) :=
  placed (facts [ask 1 (runs := runs)] [⟨1, 0, busy, none, none⟩, idle 2])
    [.join ⟨1, c 4 0, .up, x⟩, .join ⟨2, c 4 0, .up, y⟩, work 1 1]
#guard rated 30 20 [(2, [10])] = [(1, [1])]
#guard rated 20 30 [(2, [10])] = [(1, [2])]
#guard rated 20 30 [(2, [10]), (1, [9])] = [(1, [1])]
#guard rated 20 20 [(2, [9, 10, 11])] = [(1, [1])]
#guard rated 30 20 [(2, [10]), (1, [])] = [(1, [2])]
-- Nor does a job wait for the only machine where its command ran, while the next one takes a free machine.
#guard placed (facts [ask 1 0 950 (runs := [(1, [10])]), ask 2] (going := [⟨0, 0, 990, [100]⟩]))
    (two ++ [work 0 4, .place 0 [(1, c 4 0)], work 1 4, work 2 4]) = [(0, [1]), (1, [2])]
-- A machine with a GPU is not guessed to be faster for a job that needs none, nor is it tried first.
def gpuIsFast (runs : List (Nat × List Nat)) (submitted := 1000) :=
  placed (facts [ask 1 0 submitted (runs := runs)]) [.join ⟨1, c 4 9, .up, 30⟩, .join ⟨2, c 4 0, .up, 10⟩, work 1 1]
#guard gpuIsFast [] = [(1, [2])]
#guard gpuIsFast [(2, [10])] = [(1, [2])]
#guard gpuIsFast [(2, [10])] (submitted := 300) = [(1, [2])]
#guard gpuIsFast [(2, [10]), (1, [9])] = [(1, [1])]
#guard gpuIsFast [(2, [10]), (1, [9])] (submitted := 300) = [(1, [1])]
#guard gpuIsFast [(2, [10]), (1, [10])] = [(1, [2])]
-- If it never ran at all, the fastest machine comes first, and the least busy of those about as fast.
#guard rated 30 20 [] (busy := 50) = [(1, [1])]
#guard rated 100 90 [] (busy := 50) = [(1, [2])]
#guard rated 100 89 [] (busy := 50) = [(1, [1])]
-- One quick run does not make a job short, and so first.
#guard placed (facts [ask 1 0 990 (runs := [(1, [1, 9, 9])]), ask 2 0 990 (runs := [(1, [5])])])
    [machine 1 4 0, work 1 4, work 2 4] = [(2, [1])]
-- Of machines where it should finish at the same time, one without an unused GPU comes first, then the least busy. An
-- overdue job has no plan, and the same holds.
def even (gpu : Nat) (submitted := 1000) :=
  placed (facts [ask 1 0 submitted (runs := [(1, [10]), (2, [10])])] [idle 1, ⟨2, 0, 50, none, none⟩])
    [machine 1 4 gpu, machine 2 4 0, work 1 1]
#guard even 0 = [(1, [1])]
#guard even 9 = [(1, [2])]
#guard even 9 (submitted := 300) = [(1, [2])]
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
-- A job about to end gives back its own room and no more.
def after0 (n1 : Nat) := (plan (facts [ask 2 (runs := [(1, [1000]), (2, [1500])])]
    (going := [⟨0, 0, 1000, [1000]⟩, ⟨1, 0, 1000, [10]⟩])) none
    (after (two ++ [work 0 1, .place 0 [(1, c 1 0)], work 1 1, .place 1 [(n1, c 1 0)], work 2 4]))).map
    fun g => (g.node, g.done)
#guard after0 1 = [(2, 1500)]
#guard after0 2 = [(2, 1510)]
-- Jobs already planned for a machine count, by how much of it they take.
def fast (j : Nat) := ask j (runs := [(1, [100]), (2, [300])])
#guard behind 0 [100] [fast 1, fast 2] = [(1, 1), (2, 1)]
#guard placed (busy 4 4 0 [100] [fast 1, fast 2]).1 (busy 4 4 0 [100] []).2 = [(0, [1]), (2, [2])]
#guard spread (facts []) ⟨1, c 4 8, .up, 1⟩ (c 2 8) 100 = 100
#guard spread (facts []) ⟨1, c 3 1, .up, 1⟩ (c 1 0) 100 = 34
#guard spread (facts []) ⟨1, fun _ => 4, .up, 1⟩ (fun i => if i = 2 then 4 else 1) 100 = 100
-- A job does not wait if it never ran or never finished on the free machine.
#guard behind 0 [10] [ask 1 (runs := [(1, [100])])] = []
#guard behind 0 [10] [ask 1 (runs := [(1, [100]), (2, [])])] = []
-- Nor does any job wait for a machine where it never finished, or one it may not use.
#guard behind 0 [10] [ask 1 (runs := [(1, []), (2, [900])])] = []
#guard behind 0 [10] [ask 1 (only := some [2]) (runs := [(1, [100]), (2, [900])])] = []
-- Nor for memory that programs outside the pool have taken.
#guard placed (facts [twice] [⟨1, 0, 0, some 10, none⟩, idle 2] (going := [⟨0, 0, 1000, []⟩]))
    [big 1, big 2, eight 0, .place 0 [(1, uses 1 8)], eight 1] = [(0, [1]), (1, [2])]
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

#guard told (facts [ask 2 (runs := [(1, [1000]), (2, [2000])])] (going := [⟨0, 0, 1000, [900]⟩, ⟨1, 0, 1000, [950]⟩]))
    (two ++ [work 0 4, .place 0 [(1, c 4 0)], work 1 4, .place 1 [(2, c 4 0)], work 2 1]) = [(2, .room)]
-- Nor does it wait for a faster machine if programs outside the pool leave the other too little.
def crowded (ram : Nat) := told (facts [ask 2 (runs := [(1, [1000]), (2, [2000])])]
    [idle 1, ⟨2, 0, 0, some ram, none⟩] (going := [⟨0, 0, 1000, [900]⟩, ⟨1, 0, 1000, []⟩]))
  [big 1, big 2, work 0 4, .place 0 [(1, c 4 0)], eight 1, .place 1 [(2, uses 1 8)], eight 2]
#guard crowded 16 = [(2, .behind 1)]
#guard crowded 15 = [(2, .room)]

-- A job goes elsewhere after a failure.
def failedOn (l : List Nat) (now := 1000) (lost := false) := facts [ask 1 (failed := l) (lost := lost)] (now := now)
#guard placed (failedOn [2]) (two ++ [work 1 1]) = [(1, [1])]
-- Code that exited with an error on one machine is run on another next, at once.
#guard placed (facts [ask 1 (erred := [2])] (now := 100)) (two ++ [work 1 1]) = [(1, [1])]
-- The first wait is 10 from the failure at 100, and the second 20.
#guard placed (failedOn [2] 109) (two ++ [work 1 1]) = []
#guard placed (failedOn [2] 110) (two ++ [work 1 1]) = [(1, [1])]
#guard placed (failedOn [2, 2] 119) (two ++ [work 1 1]) = []
-- The first loss costs no wait and is not held against the machine. The next one is.
#guard placed (failedOn [2] 100 true) (two ++ [work 1 1]) = [(1, [2])]
#guard placed (failedOn [2, 2] 109 true) (two ++ [work 1 1]) = []
#guard placed (failedOn [2, 2] 110 true) (two ++ [work 1 1]) = [(1, [1])]
#guard pausing (facts [] (now := 209)) { ask 1 with failures := [⟨2, 100, false⟩, ⟨2, 190, false⟩] }
-- A job given up holds nothing.
def strict (asks : List Ask) := { facts asks with tooMany := 3 }
#guard placed (strict [ask 1 (submitted := 300) (failed := [1, 1, 1]), ask 2]) [machine 1 4 0, work 1 1, work 2 1]
    = [(2, [1])]
-- The oldest overdue job is promised a machine, but none that has gone quiet.
#guard promise (facts [ask 1 (submitted := 300), ask 2 (submitted := 400)] [idle 1, ⟨2, 61, 0, none, none⟩])
    (after (two ++ [work 1 1, work 2 1])) = some (1, 1)
#guard promise (facts [ask 1 (submitted := 300)]) (after [machine 1 4 0, machine 2 4 8, work 1 1]) = some (1, 1)
-- It is the one with the least work left, also when a job has outlasted its past runs or never ran there before.
def leastWork (going : List Going) :=
  told (facts [ask 1 (submitted := 300)] (going := going))
    (two ++ [work 1 4, work 7 2, .place 7 [(1, c 2 0)], work 8 2, .place 8 [(1, c 2 0)],
      work 9 4, .place 9 [(2, c 4 0)]])
#guard leastWork [⟨7, 0, 1000, [10]⟩, ⟨8, 0, 1000, [10]⟩, ⟨9, 0, 1000, [5000]⟩] = [(1, .next 1)]
#guard leastWork [⟨7, 0, 1000, [5000]⟩, ⟨8, 0, 1000, [10]⟩, ⟨9, 0, 1000, [10]⟩] = [(1, .next 2)]
#guard leastWork [⟨7, 0, 1000, [90]⟩, ⟨8, 0, 1000, [90]⟩, ⟨9, 0, 900, [10]⟩] = [(1, .next 1)]
#guard leastWork [⟨7, 0, 1000, [90]⟩, ⟨8, 0, 1000, [90]⟩, ⟨9, 0, 900, []⟩] = [(1, .next 1)]
-- None is where programs outside the pool leave too little, as that would only stop the others.
#guard promise (facts [ask 1 (submitted := 300)] [⟨1, 0, 0, none, some 4⟩]) (after [machine 1 4 0, work 1 1]) = none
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

/-! Twice the machines and jobs should cost one fill less than six times the work. One more factor makes it more than
seven. What Lean allocates shows that however busy this computer is, but a search allocates nothing and is not seen. -/
def allocated (machines submitted : Nat) : IO Nat := do
  let (ids, jobs) := ((List.range machines).map (· + 1), List.range (4 * machines))
  let f := facts (jobs.map fun j => ask (4 * machines + j) (submitted := submitted) (runs := ids.map (·, [100])))
    (ids.map idle) (going := jobs.map fun j => ⟨j, 0, 990, [100 + j]⟩)
  let s := after (ids.map (machine · 4 0) ++ jobs.map (work · 1) ++
    jobs.map (fun j => .place j [(j / 4 + 1, c 1 0)]) ++ jobs.map fun j => work (4 * machines + j) 4)
  let before ← IO.getNumHeartbeats
  let (s, goals) := fill (fun _ => 100) f s
  if (reasons f s goals).length != jobs.length then throw (IO.userError "every job should wait")
  return (← IO.getNumHeartbeats) - before
#eval do
  for submitted in [300, 990] do
    let (half, all) := (← allocated 4 submitted, ← allocated 8 submitted)
    if 7 * half ≤ all then throw (IO.userError s!"one fill took {half} steps, and {all} for twice the machines and jobs")

end Scenario
