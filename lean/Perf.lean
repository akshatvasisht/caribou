set_option autoImplicit false

namespace Lease

def MarginOK (M a b L δ σ : Nat) : Prop := L * M * b + σ * a * b ≤ (L + δ) * M * a

instance (M a b L δ σ : Nat) : Decidable (MarginOK M a b L δ σ) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Clocks run at rates from `a/M` to `b/M`. `L` is the lease, `δ` the extra wait, and `σ` the longest a stop takes.
The worker starts its timer at `r`, before it sends the renewal, which arrives at `c`. The job is handed on at `q`. -/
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
