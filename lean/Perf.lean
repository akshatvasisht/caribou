/-!
# Timing and planning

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

/-! ## Choosing

One function makes every choice: which layer split, which machine order, and local, offloaded,
pooled, rented or wait. The caller lists the options with the default first and supplies an
estimated cost for each, normally the time until the job would finish. -/
namespace Plan

variable {α : Type}

/-- Keep the current best unless a later option beats it by more than `m` percent. -/
def better (m : Nat) (f : α → Nat) (best o : α) : α :=
  if f o * (100 + m) ≤ f best * 100 then o else best

/-- `none` only when there is no option at all, which means the job waits. -/
def pick (m : Nat) (f : α → Nat) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (better m f) x)

theorem fold_mem (m : Nat) (f : α → Nat) : ∀ (xs : List α) (x : α),
    xs.foldl (better m f) x = x ∨ xs.foldl (better m f) x ∈ xs
  | [], _ => Or.inl rfl
  | y :: ys, x => by
    have ih := fold_mem m f ys (better m f x y)
    rw [List.foldl_cons]
    rcases ih with h | h
    · rw [h]; unfold better; split
      · exact Or.inr (by simp)
      · exact Or.inl rfl
    · exact Or.inr (by simp [h])

theorem fold_le (m : Nat) (f : α → Nat) : ∀ (xs : List α) (x : α),
    f (xs.foldl (better m f) x) ≤ f x
  | [], _ => Nat.le_refl _
  | y :: ys, x => by
    have ih := fold_le m f ys (better m f x y)
    have h : f (better m f x y) ≤ f x := by
      unfold better; split
      · rename_i h
        have : f y * 100 ≤ f y * (100 + m) := Nat.mul_le_mul_left _ (by omega)
        omega
      · exact Nat.le_refl _
    exact Nat.le_trans ih h

theorem pick_mem {m : Nat} {f : α → Nat} {l : List α} {b : α} (h : pick m f l = some b) : b ∈ l := by
  cases l with
  | nil => simp [pick] at h
  | cons x xs =>
    simp only [pick, Option.some.injEq] at h
    rcases fold_mem m f xs x with e | e
    · rw [← h, e]; simp
    · rw [← h]; exact List.mem_cons_of_mem _ e

/-- **The choice is within the margin of the best option**, and with margin 0 it is the best. -/
theorem pick_near_best {m : Nat} {f : α → Nat} {l : List α} {b : α} (h : pick m f l = some b) :
    ∀ o ∈ l, f b * 100 ≤ f o * (100 + m) := by
  have key : ∀ (xs : List α) (x : α), ∀ o ∈ x :: xs,
      f (xs.foldl (better m f) x) * 100 ≤ f o * (100 + m) := by
    intro xs
    induction xs with
    | nil =>
      intro x o ho
      simp at ho; subst ho
      exact Nat.mul_le_mul_left _ (by omega)
    | cons y ys ih =>
      intro x o ho
      rw [List.foldl_cons]
      have h1 := fold_le m f ys (better m f x y)
      have h1' := Nat.mul_le_mul_right 100 h1
      rcases List.mem_cons.mp ho with rfl | ho
      · have h2 := fold_le m f [y] o
        simp only [List.foldl_cons, List.foldl_nil] at h2
        have h3 : f o * 100 ≤ f o * (100 + m) := Nat.mul_le_mul_left _ (by omega)
        omega
      · rcases List.mem_cons.mp ho with rfl | ho
        · by_cases hc : f o * (100 + m) ≤ f x * 100
          · have e : better m f x o = o := by unfold better; rw [ite_eq_left hc]
            rw [e]; exact ih o o (by simp)
          · have e : better m f x o = x := by unfold better; rw [ite_eq_right hc]
            rw [e] at h1' ⊢; omega
        · exact ih _ o (by simp [ho])
  cases l with
  | nil => simp [pick] at h
  | cons x xs =>
    simp only [pick, Option.some.injEq] at h
    rw [← h]; exact key xs x

/-- Leaving the default needs a win of at least the margin. -/
theorem pick_beats_default {m : Nat} {f : α → Nat} {x b : α} {xs : List α}
    (h : pick m f (x :: xs) = some b) : b = x ∨ f b * (100 + m) ≤ f x * 100 := by
  simp only [pick, Option.some.injEq] at h
  subst h
  induction xs generalizing x with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    rw [List.foldl_cons]
    by_cases hc : f y * (100 + m) ≤ f x * 100
    · have e : better m f x y = y := by unfold better; rw [ite_eq_left hc]
      rw [e]
      right
      have := Nat.mul_le_mul_right (100 + m) (fold_le m f ys y)
      omega
    · have e : better m f x y = x := by unfold better; rw [ite_eq_right hc]
      rw [e]; exact ih

/-- **A margin that covers the error never makes things worse.** With `100·p² ≤ (100+m)·q²`, the
choice is truly no slower than the default. -/
theorem pick_never_worse {m p q : Nat} (hq : 0 < q) {f t : α → Nat} {x b : α} {xs : List α}
    (h : pick m f (x :: xs) = some b) (hcover : p * p * 100 ≤ q * q * (100 + m))
    (hlo : q * t b ≤ p * f b) (hhi : q * f x ≤ p * t x) : t b ≤ t x := by
  rcases pick_beats_default h with rfl | hb
  · exact Nat.le_refl _
  · have h1 := Nat.mul_le_mul_left (q * (100 + m)) hlo
    have h2 := Nat.mul_le_mul_left (q * p) hb
    have h3 := Nat.mul_le_mul_left (p * 100) hhi
    have h4 := Nat.mul_le_mul_right (t x) hcover
    have h5 : q * q * (100 + m) * t b ≤ q * q * (100 + m) * t x := by grind
    exact Nat.le_of_mul_le_mul_left h5 (Nat.mul_pos (Nat.mul_pos hq hq) (by omega))

/-- Every way to give `n` layers to `k` machines in order. A machine may get none. -/
def splits : Nat → Nat → List (List Nat)
  | 0, n => if n = 0 then [[]] else []
  | k + 1, n => (List.range (n + 1)).flatMap fun a => (splits k (n - a)).map (a :: ·)

/-- **No split is missed and none is wrong**, so `pick 0 cost (splits k n)` is optimal for any
cost function: slowest stage, sum of stages, or one that charges for memory that does not fit. -/
theorem mem_splits : ∀ (k n : Nat) (xs : List Nat), xs ∈ splits k n ↔ xs.length = k ∧ xs.sum = n
  | 0, n, xs => by
    unfold splits
    by_cases h : n = 0
    · subst h; cases xs <;> simp
    · cases xs <;> simp [h]; omega
  | k + 1, n, xs => by
    unfold splits
    simp only [List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, ys, hys, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_splits k (n - a) ys).mp hys
      simp [h1, h2]; omega
    · rintro ⟨h1, h2⟩
      cases xs with
      | nil => simp at h1
      | cons a ys =>
        simp at h1 h2
        exact ⟨a, by omega, ys, (mem_splits k (n - a) ys).mpr ⟨h1, by omega⟩, rfl⟩

end Plan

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
