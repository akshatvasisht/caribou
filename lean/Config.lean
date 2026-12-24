import Kernel
import Perf

/-!
# Settings

The only file to edit when tuning. The build fails if the timing is unsafe.
-/

namespace Config

/-- Resource kinds, in the order every resource vector uses. `local` is 1 or more on owned machines
and 0 on rented ones. -/
def kinds : List String := ["cores", "ram_mb", "vram_mb", "bandwidth_mbps", "local"]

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

/-- What the kernel uses. Nothing else should pass a lease length to `Pool.step`. -/
def coordinatorLease : Nat := workerLease + extraWait

theorem lease_pos : 0 < coordinatorLease := by decide

/-- Safe: the old copy is dead before the job is handed on (`Lease.lease_safe`). -/
theorem handover_safe :
    Lease.MarginOK 1000000 (1000000 - drift) (1000000 + drift) workerLease extraWait stopTime := by
  decide

/-- Live: a healthy machine is not evicted (`Renew.renew_live`). -/
theorem heartbeat_in_time : Renew.RenewOK workerLease heartbeat heartbeatDelay := by decide

/-- How far, in percent, a job's past run time may be from what it would take now. -/
def timeError : Nat := 10
/-- Going to a busier machine, or waiting for one, must save this many percent. -/
def margin : Nat := 21

/-- Past runs never send a job to a machine that is truly slower than the default. -/
theorem margin_covers {α : Type} {f t : α → Nat} {x b : α} {xs : List α}
    (h : Plan.pick margin f (x :: xs) = some b) (hlo : 100 * t b ≤ (100 + timeError) * f b)
    (hhi : 100 * f x ≤ (100 + timeError) * t x) : t b ≤ t x :=
  Plan.pick_never_worse (by decide) h (by decide) hlo hhi

end Config
