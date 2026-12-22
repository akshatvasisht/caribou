import Lean
import Kernel
import Perf
import Config

/-! # Build gate: approved axioms only, and scenarios showing the theorems are about something -/

-- Checks EVERY declaration in the project, so a new theorem cannot be left off a list.
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let ours := [`Kernel, `Perf, `Config]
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
open Pool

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
example : running (run [owned 1 4, owned 2 4, job 7 8 1, split7, .leave 2, owned 2 4, split7])
    = [(7, [1, 2])] := by decide
-- One silent machine is enough to expire the job, even while the other keeps reporting.
example : waiting (run [owned 1 4, owned 2 4, job 7 8 1, split7, .tick 60, .renew 1 [(7, 0)],
    .tick 100]) = [(7, 1)] := by decide
-- A fast reboot requeues at once.
example : waiting (run [owned 1 4, job 7 4 1, .place 7 [(1, r 4 1)], owned 1 4]) = [(7, 1)] := by decide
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
example : (run [owned 1 4, job 7 4 1, .place 7 [(1, r 4 1)], .cancel 7, .complete 7 0, job 7 4 1]).done
    = [7] := by decide
-- Filling uses the machine order given.
example : running (fill 100 [(7, [2, 1]), (8, [2, 1])] (run [owned 1 4, owned 2 4, job 7 4 1, job 8 4 1]))
    = [(8, [1]), (7, [2])] := by decide

-- A 21% margin covers 10% error and 20% does not.
example : 11 * 11 * 100 ≤ 10 * 10 * (100 + 21) ∧ ¬ 11 * 11 * 100 ≤ 10 * 10 * (100 + 20) := by decide
-- A 15% win does not justify leaving the default, a 30% win does, and no options means wait.
example : Plan.pick 21 id [100, 85] = some 100 := by decide
example : Plan.pick 21 id [100, 85, 70] = some 70 := by decide
example : Plan.pick 21 id [] = none := by decide
-- Two equal machines: overlapping requests run twice as fast split, one at a time gains nothing.
example : (Plan.pick 0 (fun xs => xs.foldl max 0) (Plan.splits 2 10)) = some [5, 5] := by decide
example : (Plan.pick 0 List.sum (Plan.splits 2 10)).map List.sum = some 10 := by decide

end Scenario
