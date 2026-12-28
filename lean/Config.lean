import Kernel
import Perf

namespace Config

def kinds : List String := ["cores", "ram_mb", "vram_mb", "local"]

abbrev Kind := Fin kinds.length
def cores : Kind := ⟨kinds.idxOf "cores", by decide⟩
def ram : Kind := ⟨kinds.idxOf "ram_mb", by decide⟩
def vram : Kind := ⟨kinds.idxOf "vram_mb", by decide⟩

-- All times in milliseconds.
def longestLease : Nat := 30 * 60 * 1000
def extraWait : Nat := 2 * 60 * 1000
def workerLease (age : Nat) : Nat := max extraWait (min age longestLease)
def stopTime : Nat := 30 * 1000
def hangLimit : Nat := 50 * 1000
def heartbeat : Nat := 30 * 1000
def heartbeatDelay : Nat := 30 * 1000
/-- Parts per million. -/
def drift : Nat := 10000

def away : Nat := extraWait / 2

/-- The only lease length to pass to `Caribou.step`. -/
def coordinatorLease (age : Nat) : Nat := workerLease age + extraWait

theorem lease_pos (age : Nat) : 0 < coordinatorLease age := by
  simp only [coordinatorLease, extraWait]; omega

theorem handover_safe (age : Nat) :
    Lease.MarginOK 1000000 (1000000 - drift) (1000000 + drift) (workerLease age)
      (coordinatorLease age - workerLease age) (hangLimit + stopTime) := by
  simp only [Lease.MarginOK, coordinatorLease, workerLease, extraWait, longestLease, drift, hangLimit, stopTime]
  omega

theorem heartbeat_in_time (age : Nat) : heartbeat + heartbeatDelay < workerLease age := by
  simp only [workerLease, heartbeat, heartbeatDelay, extraWait]; omega

theorem idle_is_alive : heartbeat < hangLimit := by decide

end Config
