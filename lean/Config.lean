import Kernel
import Perf

/-!
# Settings

The resources and the timing that the proofs depend on. The build fails if the timing is unsafe. Every other
setting is in `defaults.json`.
-/

namespace Config

/-- Resource kinds, in the order every resource vector uses. `local` is 1 or more on owned machines
and 0 on rented ones. -/
def kinds : List String := ["cores", "ram_mb", "vram_mb", "local"]

abbrev Kind := Fin kinds.length
def cores : Kind := ⟨kinds.idxOf "cores", by decide⟩
def ram : Kind := ⟨kinds.idxOf "ram_mb", by decide⟩
def vram : Kind := ⟨kinds.idxOf "vram_mb", by decide⟩

-- All times in milliseconds.
/-- A worker that has gone this long without a heartbeat reply kills its own jobs. -/
def workerLease : Nat := 30 * 60 * 1000
/-- Extra time the coordinator waits before handing the job to someone else. -/
def extraWait : Nat := 2 * 60 * 1000
/-- Longest time from a worker deciding to stop a job until the process is gone. -/
def stopTime : Nat := 30 * 1000
/-- Time between heartbeats, and the longest one may take to arrive. -/
def heartbeat : Nat := 30 * 1000
def heartbeatDelay : Nat := 30 * 1000
/-- Clocks may run this many parts per million fast or slow. -/
def drift : Nat := 10000

/-- The coordinator asks for something at every heartbeat, so if this passed without, it was away. A shorter
absence leaves every lease enough time. -/
def away : Nat := workerLease / 2

/-- What the kernel uses. Nothing else should pass a lease length to `Caribou.step`. -/
def coordinatorLease : Nat := workerLease + extraWait

theorem lease_pos : 0 < coordinatorLease := by decide

/-- Safe: the old copy is dead before the job is handed on (`Lease.lease_safe`). -/
theorem handover_safe :
    Lease.MarginOK 1000000 (1000000 - drift) (1000000 + drift) workerLease
      (coordinatorLease - workerLease) stopTime := by
  decide

/-- Live: a healthy machine is not evicted. -/
theorem heartbeat_in_time : heartbeat + heartbeatDelay < workerLease := by decide

end Config
