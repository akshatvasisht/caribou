/-!
# Caribou kernel

`step : State → Event → State` is the whole decision core. It is pure. Every event that would break
an invariant is rejected or repaired, so callers cannot put it in a bad state.

A job runs on one machine or is split over several. Both are the same thing here: a list of parts.
Resource kinds are an arbitrary type `ι`, so adding a kind needs no new proof. Core Lean only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Caribou

/-! ## Resource vectors -/

abbrev Res (ι : Type) := ι → Nat

namespace Res
variable {ι : Type}
def zero : Res ι := fun _ => 0
def add (a b : Res ι) : Res ι := fun i => a i + b i
def max (a b : Res ι) : Res ι := fun i => Nat.max (a i) (b i)
def le (a b : Res ι) : Prop := ∀ i, a i ≤ b i

theorem le_refl (a : Res ι) : le a a := fun _ => Nat.le_refl _
theorem le_trans {a b c : Res ι} (h₁ : le a b) (h₂ : le b c) : le a c :=
  fun i => Nat.le_trans (h₁ i) (h₂ i)
theorem zero_le (a : Res ι) : le zero a := fun _ => Nat.zero_le _
theorem add_le_add {a b c d : Res ι} (h₁ : le a b) (h₂ : le c d) : le (add a c) (add b d) :=
  fun i => Nat.add_le_add (h₁ i) (h₂ i)
theorem le_add_left (a b : Res ι) : le a (add b a) := fun _ => Nat.le_add_left _ _
theorem le_add_right (a b : Res ι) : le a (add a b) := fun _ => Nat.le_add_right _ _
theorem zero_add (a : Res ι) : add zero a = a := funext fun _ => Nat.zero_add _
end Res

instance {k : Nat} : DecidableRel (Res.le (ι := Fin k)) :=
  fun a b => inferInstanceAs (Decidable (∀ i, a i ≤ b i))

/-! ## Data -/

inductive Mode
  | up          -- accepts new work
  | ownerBusy   -- holds no work, takes none
  deriving DecidableEq, Repr

structure Spec (ι : Type) where
  id : Nat
  /-- Total needed, summed over every machine that runs a part. -/
  demand : Res ι
  /-- Minimum that EVERY machine running a part must grant. Also how permissions are expressed:
  a job that must stay local asks for 1 of a `local` resource that rented machines have 0 of. -/
  each : Res ι
  /-- Attempts lost so far. This is the fencing token of the current or next attempt. -/
  attempts : Nat

structure Node (ι : Type) where
  id : Nat
  cap : Res ι
  mode : Mode
  /-- How fast it did a short test when it joined. -/
  speed : Nat

/-- One machine's share of a job. Each part has its own lease, so losing any one machine is seen. -/
structure Part (ι : Type) where
  node : Nat
  demand : Res ι
  deadline : Nat

structure Alloc (ι : Type) where
  spec : Spec ι
  /-- Its lease grows with the time since it was placed. -/
  since : Nat
  parts : List (Part ι)

structure State (ι : Type) where
  nodes : List (Node ι)
  queue : List (Spec ι)
  alloc : List (Alloc ι)
  /-- Every job number below this was used. One that is neither waiting nor running is closed. -/
  next : Nat
  clock : Nat

variable {ι : Type}

def State.empty : State ι := ⟨[], [], [], 0, 0⟩

def State.ids (s : State ι) : List Nat :=
  s.queue.map (·.id) ++ s.alloc.map (·.spec.id)

/-- What the parts on the chosen machines were granted. -/
def sum (on : Nat → Bool) : List (Part ι) → Res ι
  | [] => Res.zero
  | p :: t => if on p.node then Res.add p.demand (sum on t) else sum on t

/-- Total granted on node `n`. -/
def load (l : List (Alloc ι)) (n : Nat) : Res ι := sum (· == n) (l.flatMap (·.parts))

/-- Total granted to one job. -/
def total (l : List (Part ι)) : Res ι := sum (fun _ => true) l

/-! ## Operations -/

def requeue (a : Alloc ι) : Spec ι := { a.spec with attempts := a.spec.attempts + 1 }

/-- Take back whole jobs. The token advances, so reports from the old attempt are ignored. -/
def evict (s : State ι) (pred : Alloc ι → Bool) : State ι :=
  { s with queue := s.queue ++ (s.alloc.filter pred).map requeue
           alloc := s.alloc.filter (fun a => !pred a) }

def onNode (n : Nat) (a : Alloc ι) : Bool := a.parts.any (fun p => p.node == n)
def expired (now : Nat) (a : Alloc ι) : Bool := a.parts.any (fun p => decide (p.deadline ≤ now))
def isAttempt (jid att : Nat) (a : Alloc ι) : Bool := a.spec.id == jid && a.spec.attempts == att

def doSubmit (s : State ι) (sp : Spec ι) : State ι :=
  if sp.id < s.next then s
  else { s with queue := s.queue ++ [{ sp with attempts := 0 }], next := sp.id + 1 }

def doLeave (s : State ι) (nid : Nat) : State ι :=
  let s₁ := evict s (onNode nid)
  { s₁ with nodes := s₁.nodes.filter (fun nd => nd.id != nid) }

/-- The worker has just started and is running nothing. Anything recorded on this machine is taken
back, and its capacity is replaced. This is why a fast reboot cannot strand a job. -/
def doJoin (s : State ι) (nd : Node ι) : State ι :=
  let s₁ := doLeave s nd.id
  { s₁ with nodes := nd :: s₁.nodes }

def redate (s : State ι) (now : Nat) (due : Alloc ι → Part ι → Nat) : State ι :=
  { s with
    clock := now
    alloc := s.alloc.map fun a => { a with parts := a.parts.map fun p => { p with deadline := due a p } } }

/-- Heartbeat. It names the attempts it has as `(job, attempt)`, and only those are renewed. `L` is the lease for how
long ago the attempt was placed. It never ends sooner than before: the worker may still go by an earlier answer. -/
def doRenew (L : Nat → Nat) (s : State ι) (nid : Nat) (held : List (Nat × Nat)) : State ι :=
  redate s s.clock fun a p =>
    if (a.spec.id, a.spec.attempts) ∈ held ∧ p.node = nid then max p.deadline (s.clock + L (s.clock - a.since))
    else p.deadline

/-- The time the coordinator was away counts against no lease. No machine could reach it, and one may have finished
its job meanwhile. -/
def doAway (s : State ι) (now : Nat) : State ι :=
  redate s (s.clock + (now - s.clock)) fun _ p => p.deadline + (now - s.clock)

/-- The admission check for a proposed allocation. -/
def Admissible (s : State ι) (a : Alloc ι) : Prop :=
  a.parts.isEmpty = false ∧
  Res.le a.spec.demand (total a.parts) ∧
  (∀ p ∈ a.parts, Res.le a.spec.each p.demand) ∧
  (∀ p ∈ a.parts, ∃ nd ∈ s.nodes, nd.id = p.node ∧ nd.mode = Mode.up) ∧
  (∀ nd ∈ s.nodes, Res.le (load (a :: s.alloc) nd.id) nd.cap)

instance [DecidableRel (@Res.le ι)] (s : State ι) (a : Alloc ι) : Decidable (Admissible s a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def mkAlloc (L : Nat → Nat) (now : Nat) (sp : Spec ι) (split : List (Nat × Res ι)) : Alloc ι :=
  ⟨sp, now, split.map fun x => ⟨x.1, x.2, now + L 0⟩⟩

/-- A proposal `(machine, share)` list from an untrusted planner. All parts are placed or none. -/
def doPlace [DecidableRel (@Res.le ι)] (L : Nat → Nat) (s : State ι) (jid : Nat)
    (split : List (Nat × Res ι)) : State ι :=
  match s.queue.find? (·.id == jid) with
  | none => s
  | some sp =>
    if Admissible s (mkAlloc L s.clock sp split) then
      { s with queue := s.queue.eraseP (·.id == jid), alloc := mkAlloc L s.clock sp split :: s.alloc }
    else s

def doComplete (s : State ι) (jid att : Nat) : State ι :=
  { s with alloc := s.alloc.filter (!isAttempt jid att ·) }

/-- The attempt died but the machine is fine. The job goes back to the queue. -/
def doFail (s : State ι) (jid att : Nat) : State ι := evict s (isAttempt jid att)

/-- Close a waiting or running job for good. -/
def doCancel (s : State ι) (jid : Nat) : State ι :=
  { s with queue := s.queue.filter (fun q => q.id != jid)
           alloc := s.alloc.filter (fun a => a.spec.id != jid) }

def doTick (s : State ι) (now : Nat) : State ι :=
  if now ≤ s.clock then s else evict { s with clock := now } (expired now)

inductive Event (ι : Type)
  | submit (sp : Spec ι)
  | cancel (jid : Nat)
  | join (nd : Node ι)
  /-- Refused while the machine has work: cut off is not dead, and that work may still be running. -/
  | leave (nid : Nat)
  | renew (nid : Nat) (running : List (Nat × Nat))
  | place (jid : Nat) (split : List (Nat × Res ι))
  | complete (jid att : Nat)
  | fail (jid att : Nat)
  | tick (now : Nat)
  | away (now : Nat)

def step [DecidableRel (@Res.le ι)] (L : Nat → Nat) (s : State ι) : Event ι → State ι
  | .submit sp => doSubmit s sp
  | .cancel j => doCancel s j
  | .join nd => doJoin s nd
  | .leave n => if s.alloc.any (onNode n) then s else doLeave s n
  | .renew n r => doRenew L s n r
  | .place j sp => doPlace L s j sp
  | .complete j a => doComplete s j a
  | .fail j a => doFail s j a
  | .tick t => doTick s t
  | .away t => doAway s t

/-! ## Invariants -/

structure Inv (s : State ι) : Prop where
  /-- No machine is granted more than its capacity in any resource kind. -/
  cap : ∀ nd ∈ s.nodes, Res.le (load s.alloc nd.id) nd.cap
  /-- A job is waiting or running, never both or twice. -/
  ids : s.ids.Nodup
  /-- A new job number was never used before. -/
  fresh : ∀ j ∈ s.ids, j < s.next
  /-- Every part sits on a known machine whose owner is not using it. -/
  ref : ∀ a ∈ s.alloc, ∀ p ∈ a.parts, ∃ nd ∈ s.nodes, nd.id = p.node ∧ nd.mode ≠ Mode.ownerBusy
  /-- No part outlives its lease. -/
  lease : ∀ a ∈ s.alloc, ∀ p ∈ a.parts, s.clock < p.deadline
  /-- A machine id names one machine. -/
  nodes : (s.nodes.map (·.id)).Nodup
  /-- A running job was granted everything it asked for, on every machine. -/
  granted : ∀ a ∈ s.alloc, a.parts.isEmpty = false ∧ Res.le a.spec.demand (total a.parts) ∧
    ∀ p ∈ a.parts, Res.le a.spec.each p.demand

/-! ## Lemmas -/

theorem inj_of_nodup_map {α β : Type} (f : α → β) {l : List α} (hn : (l.map f).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (h : f a = f b) : a = b := by
  induction l with grind

theorem find_perm {α : Type} {p : α → Bool} {x : α} : ∀ {l : List α}, l.find? p = some x →
    l.Perm (x :: l.eraseP p)
  | y :: ys, h => by
    cases hp : p y <;> simp only [List.find?_cons, List.eraseP_cons, hp] at h ⊢
    · exact ((find_perm h).cons y).trans (.swap ..)
    · cases h; exact .refl _

theorem sum_ge (on : Nat → Bool) {p : Part ι} (ho : on p.node = true) : ∀ {l : List (Part ι)}, p ∈ l →
    Res.le p.demand (sum on l)
  | q :: t, hp => by
    unfold sum
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [ite_eq_left ho]; exact Res.le_add_right _ _
    · split
      · exact Res.le_trans (sum_ge on ho hp) (Res.le_add_left _ _)
      · exact sum_ge on ho hp

theorem sum_zero (on : Nat → Bool) : ∀ l : List (Part ι), (∀ p ∈ l, on p.node = false) →
    sum on l = Res.zero
  | [], _ => rfl
  | p :: t, h => by simp [sum, h p (by simp), sum_zero on t fun q hq => h q (by simp [hq])]

theorem sum_append (on : Nat → Bool) (l₂ : List (Part ι)) : ∀ l₁ : List (Part ι),
    sum on (l₁ ++ l₂) = Res.add (sum on l₁) (sum on l₂)
  | [] => (Res.zero_add _).symm
  | p :: t => by
    simp only [List.cons_append, sum, sum_append on l₂ t]
    split
    · exact funext fun _ => (Nat.add_assoc ..).symm
    · rfl

theorem load_sublist (n : Nat) {l₁ l₂ : List (Alloc ι)} (h : l₁.Sublist l₂) :
    Res.le (load l₁ n) (load l₂ n) := by
  induction h with
  | slnil => exact Res.le_refl _
  | cons a _ ih =>
    simp only [load, List.flatMap_cons, sum_append]; exact Res.le_trans ih (Res.le_add_left _ _)
  | cons_cons a _ ih =>
    simp only [load, List.flatMap_cons, sum_append]; exact Res.add_le_add (Res.le_refl _) ih

theorem redate_sum (on : Nat → Bool) (due : Part ι → Nat) (l : List (Part ι)) :
    sum on (l.map fun p => { p with deadline := due p }) = sum on l := by
  induction l with grind [sum]

theorem redate_load (s : State ι) (now n : Nat) (due : Alloc ι → Part ι → Nat) :
    load (redate s now due).alloc n = load s.alloc n := by
  simp only [redate, load]
  induction s.alloc with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.flatMap_cons, sum_append, redate_sum, ih]

theorem evict_ids (s : State ι) (pred : Alloc ι → Bool) : (evict s pred).ids.Perm s.ids := by
  have hp := (List.filter_append_perm pred s.alloc).map (fun a : Alloc ι => a.spec.id)
  rw [List.perm_iff_count] at hp ⊢
  intro a
  have := hp a
  simp only [State.ids, evict, List.map_append, List.map_map, List.count_append, Function.comp_def,
    requeue] at this ⊢
  omega

def Free (s : State ι) (nid : Nat) : Prop := ∀ a ∈ s.alloc, ∀ p ∈ a.parts, p.node ≠ nid

theorem evict_free (s : State ι) (nid : Nat) : Free (evict s (onNode nid)) nid := by
  grind [Free, evict, onNode]

/-! ## Every event preserves `Inv` -/

/-- Shrinking the running set, with everything else fixed, is safe. -/
theorem Inv.shrink {s s' : State ι} (h : Inv s) (hn : s'.nodes = s.nodes)
    (ha : s'.alloc.Sublist s.alloc) (hc : s'.clock = s.clock) (hi : s'.ids.Nodup)
    (hf : ∀ j ∈ s'.ids, j < s'.next) : Inv s' where
  cap nd hnd := Res.le_trans (load_sublist _ ha) (h.cap nd (hn ▸ hnd))
  ids := hi
  fresh := hf
  ref a m p hp := by rw [hn]; exact h.ref a (ha.subset m) p hp
  lease a m p hp := by rw [hc]; exact h.lease a (ha.subset m) p hp
  nodes := by rw [hn]; exact h.nodes
  granted a m := h.granted a (ha.subset m)

theorem evict_inv {s : State ι} (h : Inv s) (pred : Alloc ι → Bool) : Inv (evict s pred) :=
  h.shrink rfl List.filter_sublist rfl ((evict_ids s pred).nodup_iff.mpr h.ids)
    fun j hj => h.fresh j ((evict_ids s pred).subset hj)

theorem doLeave_inv {s : State ι} (h : Inv s) (nid : Nat) : Inv (doLeave s nid) := by
  have := evict_inv h (onNode nid)
  have := evict_free s nid
  constructor <;> grind [doLeave, Free, Inv, State.ids]

theorem doJoin_inv {s : State ι} (h : Inv s) (nd : Node ι) : Inv (doJoin s nd) := by
  have := doLeave_inv h nd.id
  have : Free (doLeave s nd.id) nd.id := evict_free s nd.id
  constructor <;> grind [doJoin, doLeave, Free, Inv, State.ids, load, sum_zero, Res.zero_le]

theorem doSubmit_inv {s : State ι} (h : Inv s) (sp : Spec ι) : Inv (doSubmit s sp) := by
  unfold doSubmit; split
  · exact h
  · have hnew : sp.id ∉ s.ids := fun hm => by have := h.fresh _ hm; omega
    refine h.shrink rfl (.refl _) rfl ?_ fun j hj => ?_
    · have := h.ids
      simp only [State.ids, List.map_append, List.nodup_append] at *; grind
    · have := h.fresh j
      simp [State.ids] at *; grind

theorem redate_ids (s : State ι) (now : Nat) (due : Alloc ι → Part ι → Nat) :
    (redate s now due).ids = s.ids := by simp [redate, State.ids, Function.comp_def]

/-- New deadlines are safe while none has passed. -/
theorem redate_inv {s : State ι} (h : Inv s) {now : Nat} {due : Alloc ι → Part ι → Nat}
    (hd : ∀ a ∈ s.alloc, ∀ p ∈ a.parts, now < due a p) : Inv (redate s now due) := by
  have part {a p} (ha : a ∈ (redate s now due).alloc) (hp : p ∈ a.parts) :
      ∃ b ∈ s.alloc, ∃ q ∈ b.parts, q.node = p.node ∧ p.deadline = due b q := by grind [redate]
  exact {
    cap := fun nd hnd => redate_load s now nd.id due ▸ h.cap nd hnd
    ids := redate_ids s now due ▸ h.ids
    fresh := redate_ids s now due ▸ h.fresh
    ref := fun a ha p hp => by obtain ⟨b, hb, q, hq, hn, _⟩ := part ha hp; exact hn ▸ h.ref b hb q hq
    lease := fun a ha p hp => by obtain ⟨b, hb, q, hq, _, e⟩ := part ha hp; exact e ▸ hd b hb q hq
    nodes := h.nodes
    granted := fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      have := h.granted b hb
      refine ⟨by simpa using this.1, ?_, by simpa using this.2.2⟩
      rw [total, redate_sum]; exact this.2.1 }

theorem doTick_inv {s : State ι} (h : Inv s) (now : Nat) : Inv (doTick s now) := by
  unfold doTick; split
  · exact h
  · have := evict_inv h (expired now)
    constructor <;> grind [Inv, evict, expired, State.ids]

section ops
variable [DecidableRel (@Res.le ι)]

theorem doPlace_ids (L : Nat → Nat) (s : State ι) (jid : Nat) (split : List (Nat × Res ι)) :
    (doPlace L s jid split).ids.Perm s.ids := by
  unfold doPlace; split
  · rfl
  · rename_i h
    have := (find_perm h).map (·.id)
    grind [State.ids, mkAlloc]

theorem doPlace_inv {s : State ι} (h : Inv s) (L : Nat → Nat) (hL : ∀ t, 0 < L t) (jid : Nat)
    (split : List (Nat × Res ι)) : Inv (doPlace L s jid split) := by
  have := doPlace_ids L s jid split
  unfold doPlace at this ⊢; split
  · exact h
  · split
    · constructor <;> grind [Inv, Admissible, mkAlloc, State.ids]
    · exact h
end ops

/-- Closing one job takes away its number and no other. -/
theorem doComplete_ids (s : State ι) (jid att : Nat) :
    (doComplete s jid att).ids.Sublist s.ids ∧
    ∀ j ∈ s.ids, j ∈ (doComplete s jid att).ids ∨ j = jid := by
  refine ⟨(List.Sublist.refl _).append (List.filter_sublist.map _), fun j hj => ?_⟩
  simp only [doComplete, State.ids, List.mem_append, List.mem_map, List.mem_filter, isAttempt] at hj ⊢
  grind

theorem doComplete_inv {s : State ι} (h : Inv s) (jid att : Nat) : Inv (doComplete s jid att) :=
  have hsub := (doComplete_ids s jid att).1
  h.shrink rfl List.filter_sublist rfl (h.ids.sublist hsub) fun j hj => h.fresh j (hsub.subset hj)

/-- Cancelling closes the job wherever it was, and no other. -/
theorem doCancel_ids (s : State ι) (jid j : Nat) : j ∈ (doCancel s jid).ids ↔ j ∈ s.ids ∧ j ≠ jid := by
  simp only [doCancel, State.ids, List.mem_append, List.mem_map, List.mem_filter, bne_iff_ne]
  grind

theorem doCancel_inv {s : State ι} (h : Inv s) (jid : Nat) : Inv (doCancel s jid) :=
  h.shrink rfl List.filter_sublist rfl
    (h.ids.sublist ((List.filter_sublist.map _).append (List.filter_sublist.map _)))
    fun j hj => h.fresh j ((doCancel_ids s jid j).mp hj).1

section main
variable [DecidableRel (@Res.le ι)]

/-- **Every event preserves every invariant.** -/
theorem step_inv {s : State ι} (h : Inv s) (L : Nat → Nat) (hL : ∀ t, 0 < L t) (e : Event ι) :
    Inv (step L s e) := by
  cases e with
  | submit sp => exact doSubmit_inv h sp
  | cancel j => exact doCancel_inv h j
  | join nd => exact doJoin_inv h nd
  | leave n =>
    simp only [step]; split
    · exact h
    · exact doLeave_inv h n
  | renew n r => exact redate_inv h fun a ha p hp => by have := h.lease a ha p hp; have := hL (s.clock - a.since); split <;> omega
  | place j sp => exact doPlace_inv h L hL j sp
  | complete j a => exact doComplete_inv h j a
  | fail j a => exact evict_inv h _
  | tick t => exact doTick_inv h t
  | away t => exact redate_inv h fun a ha p hp => by have := h.lease a ha p hp; omega

theorem empty_inv : Inv (State.empty : State ι) := by
  constructor <;> simp [State.empty, State.ids]

/-- **No job is lost.** Only cancelling or completing a job closes it. -/
theorem step_keeps (L : Nat → Nat) (s : State ι) (e : Event ι) {j : Nat} (hj : j ∈ s.ids)
    (hc : e ≠ .cancel j) (hd : ∀ a, e ≠ .complete j a) : j ∈ (step L s e).ids := by
  cases e <;> grind [step, doSubmit, doJoin, doLeave, doFail, doTick, State.ids, doCancel_ids, evict_ids,
    doRenew, doAway, redate_ids, doPlace_ids, doComplete_ids]

/-- **A closed job never comes back,** and nothing appears that was not submitted. -/
theorem step_closed (L : Nat → Nat) (s : State ι) (e : Event ι) {j : Nat} (hn : j < s.next) (hj : j ∉ s.ids) :
    j < (step L s e).next ∧ j ∉ (step L s e).ids := by
  cases e <;> grind [step, doSubmit, doCancel, doJoin, doLeave, doRenew, doPlace, doComplete, doFail, doTick,
    doAway, redate, evict, State.ids, doCancel_ids, evict_ids, redate_ids, doPlace_ids, doComplete_ids]

/-! ## What that buys -/

/-- **Owner first.** A machine whose owner is active holds no part of any job. -/
theorem owner_busy_holds_nothing {s : State ι} (h : Inv s) {nd : Node ι} (hnd : nd ∈ s.nodes)
    (hb : nd.mode = Mode.ownerBusy) : Free s nd.id := by grind [Free, Inv, inj_of_nodup_map]

/-- **Permissions hold.** A job that needs any amount of resource `i` on every machine never has a
part on a machine with none of it, however it was split. With `i` a `local` resource, this says a
job without rent permission never runs on a rented machine. -/
theorem never_on_node_lacking {s : State ι} (h : Inv s) {nd : Node ι} (hnd : nd ∈ s.nodes)
    {i : ι} (h0 : nd.cap i = 0) {a : Alloc ι} (ha : a ∈ s.alloc) (hi : 0 < a.spec.each i) :
    ∀ p ∈ a.parts, p.node ≠ nd.id := by
  intro p hp heq
  have h1 := (h.granted a ha).2.2 p hp i
  have h2 : p.demand i ≤ load s.alloc nd.id i :=
    sum_ge (· == nd.id) (by simp [heq]) (List.mem_flatMap.mpr ⟨a, ha, hp⟩) i
  have h3 : load s.alloc nd.id i ≤ nd.cap i := h.cap nd hnd i
  omega

/-- **Forgetting a machine never takes a job back,** so none can start again while it still runs there. -/
theorem leave_keeps_work (L : Nat → Nat) (s : State ι) (n : Nat) :
    (step L s (.leave n)).alloc = s.alloc ∧ (step L s (.leave n)).queue = s.queue := by
  simp only [step]; split
  · simp
  · simp_all [doLeave, evict]

/-! ### Fencing -/

theorem alloc_unique {s : State ι} (h : Inv s) {a b : Alloc ι} (ha : a ∈ s.alloc) (hb : b ∈ s.alloc)
    (e : a.spec.id = b.spec.id) : a = b :=
  inj_of_nodup_map (·.spec.id) (List.nodup_append.mp h.ids).2.1 ha hb e

/-- **A report from an old attempt changes nothing.** -/
theorem stale_report {s : State ι} (h : Inv s) {a₀ : Alloc ι} (ha₀ : a₀ ∈ s.alloc) {att : Nat}
    (hatt : att ≠ a₀.spec.attempts) : doComplete s a₀.spec.id att = s ∧ doFail s a₀.spec.id att = s := by
  have hf : ∀ a ∈ s.alloc, isAttempt a₀.spec.id att a = false := by grind [isAttempt, alloc_unique]
  have keep : s.alloc.filter (!isAttempt a₀.spec.id att ·) = s.alloc := by simpa using hf
  have gone : s.alloc.filter (isAttempt a₀.spec.id att) = [] := by simpa using hf
  simp [doComplete, doFail, evict, keep, gone]

/-! ### Recovery -/

/-- Whatever takes a job back puts it in the queue with the next token and nothing else changed. -/
theorem evict_requeues (s : State ι) (pred : Alloc ι → Bool) {a : Alloc ι} (ha : a ∈ s.alloc)
    (hp : pred a = true) :
    ⟨a.spec.id, a.spec.demand, a.spec.each, a.spec.attempts + 1⟩ ∈ (evict s pred).queue :=
  List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, hp⟩, rfl⟩)

/-- **A crashed job is recovered even though its machine stays healthy.** However many heartbeats
arrive, from any machines, if none of them lists this attempt then the job is back in the queue at
the first tick past its deadline. -/
theorem unlisted_job_recovered (L : Nat → Nat) {a : Alloc ι} {p : Part ι} (hp : p ∈ a.parts)
    (beats : List (Nat × List (Nat × Nat))) {s : State ι} (ha : a ∈ s.alloc)
    (hb : ∀ b ∈ beats, (a.spec.id, a.spec.attempts) ∉ b.2) {now : Nat} (hc : s.clock < now)
    (hd : p.deadline ≤ now) :
    requeue a ∈ (doTick (beats.foldl (fun s b => doRenew L s b.1 b.2) s) now).queue := by
  induction beats generalizing s with
  | nil => grind [doTick, evict_requeues, expired, requeue]
  | cons b t ih =>
    refine ih (List.mem_map.mpr ⟨a, ha, ?_⟩) (fun c hc => hb c (by simp [hc])) hc
    simp [hb b (by simp)]

/-- **A heartbeat renews what it lists,** so a job is not handed on while its machine still reports it. -/
theorem listed_job_renewed (L : Nat → Nat) {s : State ι} {a : Alloc ι} (ha : a ∈ s.alloc) (nid : Nat)
    {held : List (Nat × Nat)} (hh : (a.spec.id, a.spec.attempts) ∈ held) :
    { a with parts := a.parts.map fun p =>
        { p with deadline := if p.node = nid then max p.deadline (s.clock + L (s.clock - a.since)) else p.deadline } }
      ∈ (doRenew L s nid held).alloc :=
  List.mem_map.mpr ⟨a, ha, by simp [hh]⟩

/-- **A reboot strands nothing.** When a machine joins, every job with a part on it is requeued. -/
theorem join_requeues (s : State ι) (nd : Node ι) {a : Alloc ι} (ha : a ∈ s.alloc)
    {p : Part ι} (hp : p ∈ a.parts) (hn : p.node = nd.id) : requeue a ∈ (doJoin s nd).queue :=
  evict_requeues s _ ha (List.any_eq_true.mpr ⟨p, hp, by simp [hn]⟩)

/-! ## Filling idle machines -/

/-- What a job needs when it runs whole on one machine. -/
def need (q : Spec ι) : Res ι := Res.max q.demand q.each

def Fits (s : State ι) (q : Spec ι) (nd : Node ι) : Prop :=
  Res.le (Res.add (need q) (load s.alloc nd.id)) nd.cap

instance (s : State ι) (q : Spec ι) (nd : Node ι) : Decidable (Fits s q nd) :=
  inferInstanceAs (Decidable (Res.le _ _))

def placeOn (L : Nat → Nat) (s : State ι) (q : Spec ι) (n : Nat) : State ι := doPlace L s q.id [(n, need q)]

/-- Try machines in the given order until one takes job `q`. -/
def tryJob (L : Nat → Nat) (q : Spec ι) : List Nat → State ι → State ι
  | [], s => s
  | n :: ns, s =>
    if q.id ∈ (placeOn L s q n).queue.map (·.id) then tryJob L q ns s else placeOn L s q n

theorem queue_unique {s : State ι} (h : Inv s) {a b : Spec ι} (ha : a ∈ s.queue) (hb : b ∈ s.queue)
    (e : a.id = b.id) : a = b :=
  inj_of_nodup_map (·.id) (List.nodup_append.mp h.ids).1 ha hb e

theorem doPlace_mono (L : Nat → Nat) (s : State ι) (j : Nat) (sp : List (Nat × Res ι)) :
    (doPlace L s j sp).nodes = s.nodes ∧ (doPlace L s j sp).queue.Sublist s.queue ∧
    s.alloc.Sublist (doPlace L s j sp).alloc := by grind [doPlace]

/-- **A placement that fits is always accepted.** -/
theorem placeOn_accepts (L : Nat → Nat) {s : State ι} (h : Inv s) {q : Spec ι} (hq : q ∈ s.queue)
    {nd : Node ι} (hnd : nd ∈ s.nodes) (hup : nd.mode = Mode.up) (hfit : Fits s q nd) :
    q.id ∉ (placeOn L s q nd.id).queue.map (·.id) := by
  unfold placeOn doPlace; split
  · grind
  · rename_i sp htake
    obtain rfl : sp = q := by grind [queue_unique]
    have hadm : Admissible s (mkAlloc L s.clock sp [(nd.id, need sp)]) := by
      refine ⟨rfl, fun i => Nat.le_max_left _ _, ?_, ?_, fun m hm => ?_⟩
      · simp [mkAlloc, need, Res.le, Res.max, Nat.le_max_right]
      · simpa [mkAlloc] using ⟨nd, hnd, rfl, hup⟩
      · have := inj_of_nodup_map (·.id) h.nodes hm hnd
        have := h.cap m hm
        by_cases e : m.id = nd.id <;> grind [load, mkAlloc, sum, Fits]
    rw [ite_eq_left hadm]
    have := ((find_perm htake).map (·.id)).nodup_iff.mp (List.nodup_append.mp h.ids).1
    grind

theorem tryJob_mono (L : Nat → Nat) (q : Spec ι) (ns : List Nat) (s : State ι) :
    (tryJob L q ns s).nodes = s.nodes ∧ (tryJob L q ns s).queue.Sublist s.queue ∧
    s.alloc.Sublist (tryJob L q ns s).alloc := by
  induction ns with grind [tryJob, placeOn, doPlace_mono]

theorem tryJob_inv (L : Nat → Nat) (hL : ∀ t, 0 < L t) (q : Spec ι) (ns : List Nat) {s : State ι} (h : Inv s) :
    Inv (tryJob L q ns s) := by
  induction ns with grind [tryJob, placeOn, doPlace_inv]

theorem Fits.anti {s s' : State ι} {q : Spec ι} {nd : Node ι} (ha : s.alloc.Sublist s'.alloc)
    (h : Fits s' q nd) : Fits s q nd :=
  Res.le_trans (Res.add_le_add (Res.le_refl _) (load_sublist _ ha)) h

theorem tryJob_blocked (L : Nat → Nat) (q : Spec ι) {s : State ι} (h : Inv s) (ns : List Nat)
    (hq : q ∈ (tryJob L q ns s).queue) :
    ∀ nd ∈ s.nodes, nd.id ∈ ns → nd.mode = Mode.up → ¬ Fits (tryJob L q ns s) q nd := by
  induction ns with grind [tryJob, placeOn_accepts, tryJob_mono, Fits.anti]

end main
end Caribou
