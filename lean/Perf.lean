/-!
# Timing and score

These are statements about a cost model. They hold for whatever numbers are measured; they do not
say the measurements are right. Core Lean only.
-/

set_option autoImplicit false

/-! ## Lease timing: when is it safe to hand a job to another machine?

Worker and coordinator run on different clocks. All durations are natural numbers in one unit.
Clock rates are bounded by the fractions `a/M` (slowest) and `b/M` (fastest). -/

namespace Lease

/-- `a/M` is the slowest clock rate we allow, `b/M` the fastest.  `L` is the lease length,
`δ` the extra wait before re-queueing, `σ` the worst-case time from "worker decides to stop"
(including its polling period) until nothing of that attempt is running. -/
def MarginOK (M a b L δ σ : Nat) : Prop := L * M * b + σ * a * b ≤ (L + δ) * M * a

instance (M a b L δ σ : Nat) : Decidable (MarginOK M a b L δ σ) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- **Lease safety.**  Real times `r ≤ c ≤ q`:
* `r`: the worker starts its lease timer (it does so *before* sending the renewal);
* `c`: the coordinator receives the renewal and starts its timer;
* `q`: the coordinator re-queues, only after its own timer shows `L + δ`.

Assumptions: (hW) the worker obeys its timer: once a clock running at least at rate `a/M` has had
time to count `L`, it is fully stopped `σ` later; (hC) the coordinator waited until a clock running at
most at rate `b/M` could have counted `L + δ`.  Conclusion: the old attempt is dead by `q`. -/
theorem lease_safe (M a b L δ σ : Nat) (ha : 0 < a) (hb : 0 < b)
    (margin : MarginOK M a b L δ σ)
    (r c q dead : Nat) (hrc : r ≤ c) (hcq : c ≤ q)
    (hW : ∀ e, L * M ≤ e * a → dead ≤ r + e + σ)
    (hC : (L + δ) * M ≤ (q - c) * b) : dead ≤ q := by
  obtain ⟨x, hx⟩ : ∃ x, q = c + x := ⟨q - c, by omega⟩
  have hqc : q - c = x := by omega
  rw [hqc] at hC
  unfold MarginOK at margin
  have h1 : (L + δ) * M * a ≤ x * b * a := Nat.mul_le_mul_right a hC
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hσ : σ ≤ x := by
    have h2 : σ * (a * b) ≤ x * (a * b) := by grind
    exact Nat.le_of_mul_le_mul_right h2 hab
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hσ
  have h3 : L * M * b ≤ (y * a) * b := by grind
  have key : L * M ≤ y * a := Nat.le_of_mul_le_mul_right h3 hb
  have := hW y key
  omega

end Lease

/-! ## Heartbeat timing: a healthy machine is not evicted -/
namespace Renew

def RenewOK (L R ρ : Nat) : Prop := R + ρ < L
instance (L R ρ : Nat) : Decidable (RenewOK L R ρ) := inferInstanceAs (Decidable (_ < _))

/-- If the last renewal at `t0` set `deadline = t0 + L`, and the next renewal lands by `t0 + R + ρ`,
then at every coordinator time `now ≤ t0 + R + ρ` the lease is still live (`now < t0 + L`), so a healthy machine is not evicted. -/
theorem renew_live {L R ρ t0 now : Nat} (h : RenewOK L R ρ) (hnow : now ≤ t0 + R + ρ) :
    now < t0 + L := by unfold RenewOK at h; omega

end Renew

/-! ## Quality score

A schedule is, for each machine, its speed and the time each job took there with the work it held. The
bound assumes a machine runs its jobs one after another. `compare.py` scores against it. -/
namespace Sched

abbrev Machine := Nat × List (Nat × Nat)

def makespan : List Machine → Nat
  | [] => 0
  | m :: t => max (m.2.map (·.1)).sum (makespan t)

def work : List Machine → Nat
  | [] => 0
  | m :: t => (m.2.map (·.2)).sum + work t

theorem work_le (speed : Nat) : ∀ l : List (Nat × Nat), (∀ j ∈ l, j.2 ≤ speed * j.1) →
    (l.map (·.2)).sum ≤ speed * (l.map (·.1)).sum
  | [], _ => by simp
  | j :: t, h => by
    have h1 := h j (by simp)
    have h2 := work_le speed t (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega

/-- **No schedule beats this.** If no job goes faster than its machine's speed, all the work divided by
all the speed is a floor on the finish time, however unequal the machines are. -/
theorem finish_floor : ∀ (ms : List Machine), (∀ m ∈ ms, ∀ j ∈ m.2, j.2 ≤ m.1 * j.1) →
    work ms ≤ (ms.map (·.1)).sum * makespan ms
  | [], _ => by simp [work]
  | m :: t, h => by
    have h1 := work_le m.1 m.2 (h m (by simp))
    have h2 := finish_floor t (fun x hx => h x (by simp [hx]))
    have h3 := Nat.mul_le_mul_left m.1 (Nat.le_max_left (m.2.map (·.1)).sum (makespan t))
    have h4 := Nat.mul_le_mul_left (t.map (·.1)).sum (Nat.le_max_right (m.2.map (·.1)).sum (makespan t))
    simp only [work, makespan, List.map_cons, List.sum_cons, Nat.add_mul]
    omega

end Sched
