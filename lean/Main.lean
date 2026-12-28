import Lean.Data.Json
import Config
import Order

/-!
# The kernel as a program

One JSON object per line in, one per line out. It keeps no state of its own. The caller stores the
returned state durably before acting on it, and passes it back next time.
-/

open Lean Caribou Config

abbrev R := Res Kind

variable {α : Type}
def get [FromJson α] (j : Json) (k : String) : Except String α := j.getObjValAs? α k

instance : ToJson R := ⟨fun r => .mkObj (List.ofFn fun i : Kind => (kinds[i], toJson (r i)))⟩
instance : FromJson R := ⟨fun j => do
  let amounts ← Vector.ofFnM fun i : Kind => get j kinds[i]
  return (amounts[·])⟩

deriving instance ToJson, FromJson for Mode
deriving instance FromJson for Failure, Ask, Going, Seen

instance : ToJson (Spec Kind) := ⟨fun s => .mkObj
  [("id", toJson s.id), ("demand", toJson s.demand), ("each", toJson s.each),
   ("attempts", toJson s.attempts)]⟩
instance : FromJson (Spec Kind) := ⟨fun j => do
  return ⟨← get j "id", ← get j "demand", ← get j "each", ← get j "attempts"⟩⟩

instance : ToJson (Node Kind) := ⟨fun n => .mkObj
  [("id", toJson n.id), ("cap", toJson n.cap), ("mode", toJson n.mode), ("speed", toJson n.speed)]⟩
instance : FromJson (Node Kind) := ⟨fun j => do
  return ⟨← get j "id", ← get j "cap", ← get j "mode", ← get j "speed"⟩⟩

instance : ToJson (Part Kind) := ⟨fun p => .mkObj
  [("node", toJson p.node), ("demand", toJson p.demand), ("deadline", toJson p.deadline)]⟩
instance : FromJson (Part Kind) := ⟨fun j => do
  return ⟨← get j "node", ← get j "demand", ← get j "deadline"⟩⟩

instance : ToJson (Alloc Kind) := ⟨fun a => .mkObj
  [("spec", toJson a.spec), ("since", toJson a.since), ("parts", toJson a.parts)]⟩
instance : FromJson (Alloc Kind) := ⟨fun j => do return ⟨← get j "spec", ← get j "since", ← get j "parts"⟩⟩

instance : FromJson (Wish Kind) := ⟨fun j => do
  let given ← j.getObjVal? "given"
  let given : Vector (Option Nat) _ ← Vector.ofFnM fun i : Kind => fromJson? (given.getObjValD kinds[i])
  return ⟨(given[·]), ← get j "least", ← get j "learned", ← get j "each", ← get j "only"⟩⟩

instance : ToJson (State Kind) := ⟨fun s => .mkObj
  [("nodes", toJson s.nodes), ("queue", toJson s.queue), ("alloc", toJson s.alloc),
   ("next", toJson s.next), ("clock", toJson s.clock)]⟩
instance : FromJson (State Kind) := ⟨fun j => do
  return ⟨← get j "nodes", ← get j "queue", ← get j "alloc", ← get j "next", ← get j "clock"⟩⟩

def facts (now : Nat) (j : Json) : Except String (Facts Kind) := do
  return {
    asks := ← get j "asks", going := ← get j "going", seen := ← get j "seen", drained := ← get j "drained"
    trouble := ← get j "trouble", cores := Config.cores, gpu := Config.vram, ram := Config.ram, silence := workerLease 0
    now, step := ← get j "step", leastDisk := ← get j "leastDisk", patience := ← get j "patience"
    pause := ← get j "pause", tooMany := ← get j "tooMany", mostLost := ← get j "mostLost"
    rest := ← get j "rest" }

instance : ToJson Shut := ⟨fun
  | .drained => "drained" | .owner => "owner" | .silent => "silent" | .memory => "memory" | .disk => "disk"⟩
instance : ToJson Why := ⟨fun
  | .tooBig => "tooBig" | .pausing => "pausing" | .room => "room"
  | .shut nodes => .mkObj [("shut", toJson nodes)]
  | .next n => .mkObj [("next", toJson n)] | .behind n => .mkObj [("behind", toJson n)]⟩

/-- Every request advances the clock first, so an expired lease can never be renewed. -/
def apply (now : Nat) (s : State Kind) (j : Json) : Except String (State Kind × List (String × Json)) := do
  let s := if s.clock + Config.away < now then step coordinatorLease s (.away now) else s
  let told := [("expired", toJson ((s.alloc.filter (expired now)).map (·.spec.id)))]
  let s := step coordinatorLease s (.tick now)
  let run (e : Event Kind) := pure (step coordinatorLease s e, told)
  match ← (get j "type" : Except String String) with
  | "submit" =>
    let wish : Wish Kind ← get j "wish"
    let demand := book Config.ram Config.cores wish s.nodes
    if demand Config.cores = 0 ∨ demand Config.ram = 0 then
      throw "a job needs at least 1 core and 1 MB of memory"
    if refused wish (← get j "named") s.nodes then
      throw "this needs more than any machine it may use has. What each lends: caribou status"
    let job ← get j "job"
    if job < s.next then throw s!"job numbers must go up, and {s.next} is next"
    run (.submit ⟨job, demand, wish.each, 0⟩)
  | "cancel" => run (.cancel (← get j "job"))
  | "join" => run (.join (← get j "node"))
  | "leave" => run (.leave (← get j "node"))
  | "renew" => run (.renew (← get j "node") (← get j "running"))
  | "complete" => run (.complete (← get j "job") (← get j "attempt"))
  | "fail" => run (.fail (← get j "job") (← get j "attempt"))
  | "fill" =>
    let f ← facts s.clock (← j.getObjVal? "facts")
    let (s, goals) := fill coordinatorLease f s
    return (s, told ++ [
      ("waiting", toJson (reasons f s goals)),
      ("resting", toJson ((s.nodes.map (·.id)).filter (resting f))),
      ("silent", toJson ((s.nodes.filter (!answers f ·)).map (·.id)))])
  | t => throw s!"unknown event {t}"

-- A job outlives an absence of the coordinator, and a heartbeat is granted its lease, not the worker's.
#guard ((apply 9999999 ⟨[], [], [⟨⟨7, Res.zero, Res.zero, 0⟩, 2, [⟨1, Res.zero, 9⟩]⟩], 8, 0⟩
    (.mkObj [("type", "renew"), ("node", 1), ("running", toJson [(7, 0)])])).toOption.map fun r =>
      r.1.alloc.flatMap (·.parts.map (·.deadline))) = some [9999999 + coordinatorLease 9999997]

-- The program refuses a kernel that was built from other rules than its own copy of these files.
def source : String :=
  (include_str "Kernel.lean") ++ (include_str "Order.lean") ++ (include_str "Config.lean") ++ (include_str "Main.lean")

def handle (j : Json) : Except String Json := do
  if let .ok _ := j.getObjVal? "config" then
    return .mkObj [("source", source), ("workerLease", toJson longestLease), ("coordinatorLease", toJson (longestLease + extraWait)),
      ("stopTime", toJson stopTime), ("hangLimit", toJson hangLimit), ("heartbeat", toJson heartbeat)]
  let before : State Kind ← get j "state"
  let (now, told) ← apply (← get j "now") before (← j.getObjVal? "event")
  let open' := Std.HashSet.ofList now.ids
  let closed := before.ids.filter (!open'.contains ·)
  return .mkObj ([("state", toJson now), ("closed", toJson closed)] ++ told)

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
