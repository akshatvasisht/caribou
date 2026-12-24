import Kernel
import Perf

/-!
# Settings

The resources and the timing that the proofs depend on. The build fails if the timing is unsafe. Every other
setting is in `defaults.json`.
-/

namespace Config

/-- `local` is 1 or more on owned machines and 0 on rented ones. -/
def kinds : List String := ["cores", "ram_mb", "vram_mb", "local"]

abbrev Kind := Fin kinds.length
def cores : Kind := ⟨kinds.idxOf "cores", by decide⟩
def ram : Kind := ⟨kinds.idxOf "ram_mb", by decide⟩
def vram : Kind := ⟨kinds.idxOf "vram_mb", by decide⟩

-- All times in milliseconds.
/-- A worker that has gone this long without a heartbeat reply kills its own jobs, however long they have run. -/
def longestLease : Nat := 30 * 60 * 1000
/-- Extra time the coordinator waits before handing the job to someone else. -/
def extraWait : Nat := 2 * 60 * 1000
/-- Waiting for a machine that is cut off can save as much work as the job has done there, so it lasts that long.
Less than the extra wait would save little of the time until the job starts elsewhere. -/
def workerLease (age : Nat) : Nat := max extraWait (min age longestLease)
/-- Longest time from a worker deciding to stop a job until the process is gone. -/
def stopTime : Nat := 30 * 1000
/-- systemd kills and restarts a worker or a coordinator that says nothing for this long. -/
def hangLimit : Nat := 50 * 1000
/-- Time between heartbeats, and the longest one may take to arrive. -/
def heartbeat : Nat := 30 * 1000
def heartbeatDelay : Nat := 30 * 1000
/-- Clocks may run this many parts per million fast or slow. -/
def drift : Nat := 10000

/-- The coordinator asks for something at every heartbeat, so if this passed without, it was away. A shorter
absence leaves every lease enough time. -/
def away : Nat := extraWait / 2

/-- What the kernel uses. Nothing else should pass a lease length to `Caribou.step`. -/
def coordinatorLease (age : Nat) : Nat := workerLease age + extraWait

theorem lease_pos (age : Nat) : 0 < coordinatorLease age := by
  simp only [coordinatorLease, extraWait]; omega

/-- Safe: the old copy is dead before the job is handed on (`Lease.lease_safe`), even if its worker hangs. -/
theorem handover_safe (age : Nat) :
    Lease.MarginOK 1000000 (1000000 - drift) (1000000 + drift) (workerLease age)
      (coordinatorLease age - workerLease age) (hangLimit + stopTime) := by
  simp only [Lease.MarginOK, coordinatorLease, workerLease, extraWait, longestLease, drift, hangLimit, stopTime]
  omega

/-- Live: a healthy machine is not evicted. -/
theorem heartbeat_in_time (age : Nat) : heartbeat + heartbeatDelay < workerLease age := by
  simp only [workerLease, heartbeat, heartbeatDelay, extraWait]; omega

/-- Live: a coordinator with nothing to do, which wakes at each heartbeat, is not taken for one that hangs. -/
theorem idle_is_alive : heartbeat < hangLimit := by decide

end Config
