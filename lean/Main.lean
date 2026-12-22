import Lean.Data.Json
import Config

/-!
# The kernel as a program

One JSON object per line in, one per line out. It keeps no state of its own. The caller stores the
returned state durably before acting on it, and passes it back next time. Every request format is in
`examples.jsonl`.
-/

open Lean Pool Config

abbrev R := Res Kind

instance : ToJson R := ⟨fun r => toJson (List.ofFn r)⟩
instance : FromJson R := ⟨fun j => do
  let l : List Nat ← fromJson? j
  if h : l.length = kinds.length then return fun i => l[i.val]'(by rw [h]; exact i.isLt)
  else throw s!"expected {kinds.length} resource values: {kinds}"⟩

instance : ToJson Mode := ⟨fun
  | .up => "up" | .suspect => "suspect" | .ownerBusy => "ownerBusy"⟩
instance : FromJson Mode := ⟨fun j => do
  match ← j.getStr? with
  | "up" => return .up | "suspect" => return .suspect | "ownerBusy" => return .ownerBusy
  | m => throw s!"unknown mode {m}"⟩

variable {α : Type}
def get [FromJson α] (j : Json) (k : String) : Except String α := j.getObjValAs? α k

instance : ToJson (Spec Kind) := ⟨fun s => .mkObj
  [("id", toJson s.id), ("demand", toJson s.demand), ("each", toJson s.each),
   ("attempts", toJson s.attempts)]⟩
instance : FromJson (Spec Kind) := ⟨fun j => do
  return ⟨← get j "id", ← get j "demand", ← get j "each", (get j "attempts").toOption.getD 0⟩⟩

instance : ToJson (Node Kind) := ⟨fun n => .mkObj
  [("id", toJson n.id), ("cap", toJson n.cap), ("mode", toJson n.mode)]⟩
instance : FromJson (Node Kind) := ⟨fun j => do
  return ⟨← get j "id", ← get j "cap", ← get j "mode"⟩⟩

instance : ToJson (Part Kind) := ⟨fun p => .mkObj
  [("node", toJson p.node), ("demand", toJson p.demand), ("deadline", toJson p.deadline)]⟩
instance : FromJson (Part Kind) := ⟨fun j => do
  return ⟨← get j "node", ← get j "demand", ← get j "deadline"⟩⟩

instance : ToJson (Alloc Kind) := ⟨fun a => .mkObj
  [("spec", toJson a.spec), ("parts", toJson a.parts)]⟩
instance : FromJson (Alloc Kind) := ⟨fun j => do return ⟨← get j "spec", ← get j "parts"⟩⟩

instance : ToJson (State Kind) := ⟨fun s => .mkObj
  [("nodes", toJson s.nodes), ("queue", toJson s.queue), ("alloc", toJson s.alloc),
   ("done", toJson s.done), ("clock", toJson s.clock)]⟩
instance : FromJson (State Kind) := ⟨fun j => do
  return ⟨← get j "nodes", ← get j "queue", ← get j "alloc", ← get j "done", ← get j "clock"⟩⟩

/-- Every request advances the clock first, so an expired lease can never be renewed. -/
def apply (now : Nat) (s : State Kind) (j : Json) : Except String (State Kind) := do
  let s := step coordinatorLease s (.tick now)
  let run (e : Event Kind) : Except String (State Kind) := return step coordinatorLease s e
  match ← (get j "type" : Except String String) with
  | "tick" => return s
  | "submit" => run (.submit (← get j "job"))
  | "cancel" => run (.cancel (← get j "job"))
  | "join" => run (.join (← get j "node"))
  | "leave" => run (.leave (← get j "node"))
  | "ownerActive" => run (.ownerActive (← get j "node"))
  | "ownerIdle" => run (.ownerIdle (← get j "node"))
  | "suspect" => run (.suspect (← get j "node"))
  | "renew" => run (.renew (← get j "node") (← get j "running"))
  | "place" => run (.place (← get j "job") (← get j "split"))
  | "complete" => run (.complete (← get j "job") (← get j "attempt"))
  | "fail" => run (.fail (← get j "job") (← get j "attempt"))
  | "fill" => return fill coordinatorLease (← get j "plan") s
  | t => throw s!"unknown event {t}"

/-- `pick` over a list of costs, returning the position of the winner. -/
def pickIndex (margin : Nat) (costs : List Nat) : Option Nat :=
  (Plan.pick margin (·.1) costs.zipIdx).map (·.2)

/-- Machines in pipeline order. A stage costs `fixed + perLayer × layers`, or nothing if unused.
`stream` is one request at a time, where stages add up. Otherwise many requests overlap and the
slowest stage sets the pace. -/
def split (layers : Nat) (perLayer fixed maxLayers : List Nat) (stream : Bool) :
    Option (List Nat × Nat) :=
  let stages (xs : List Nat) := (xs.zip (perLayer.zip fixed)).map fun (n, p, f) =>
    if n = 0 then 0 else f + p * n
  let cost (xs : List Nat) := if stream then (stages xs).sum else (stages xs).foldl max 0
  let ok := (Plan.splits perLayer.length layers).filter fun xs =>
    (xs.zip maxLayers).all fun (n, m) => decide (n ≤ m)
  (Plan.pick 0 cost ok).map fun xs => (xs, cost xs)

def handle (j : Json) : Except String Json := do
  if let .ok _ := j.getObjVal? "config" then
    return .mkObj [("kinds", toJson kinds), ("workerLease", toJson workerLease),
      ("coordinatorLease", toJson coordinatorLease), ("stopTime", toJson stopTime),
      ("heartbeat", toJson heartbeat)]
  if let .ok p := j.getObjVal? "pick" then
    return .mkObj [("index", toJson (pickIndex (← get p "margin") (← get p "costs")))]
  if let .ok p := j.getObjVal? "split" then
    let ms : List Json ← get p "machines"
    let r := split (← get p "layers") (← ms.mapM (get · "perLayer")) (← ms.mapM (get · "fixed"))
      (← ms.mapM (get · "maxLayers")) (← get p "stream")
    return .mkObj [("layers", toJson (r.map (·.1))), ("cost", toJson (r.map (·.2)))]
  let s : State Kind ← match j.getObjVal? "state" with
    | .ok .null | .error _ => pure State.empty
    | .ok v => fromJson? v
  return .mkObj [("state", toJson (← apply (← get j "now") s (← j.getObjVal? "event")))]

partial def loop (i o : IO.FS.Stream) : IO Unit := do
  let line ← i.getLine
  if line.isEmpty then return
  let out := match Json.parse line >>= handle with
    | .ok r => r
    | .error e => .mkObj [("error", toJson e)]
  o.putStrLn out.compress
  o.flush
  loop i o

def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout)
