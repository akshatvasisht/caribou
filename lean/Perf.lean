/-!
# Timing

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
