/-!
# Pool kernel

`step : State → Event → State` is the whole decision core. It is pure. Every event that would break
an invariant is rejected or repaired, so callers cannot put it in a bad state.

A job runs on one machine or is split over several. Both are the same thing here: a list of parts.
Resource kinds are an arbitrary type `ι`, so adding a kind needs no new proof. Core Lean only.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Pool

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
theorem add_zero (a : Res ι) : add a zero = a := rfl
theorem zero_add (a : Res ι) : add zero a = a := funext fun _ => Nat.zero_add _
end Res

instance {k : Nat} : DecidableRel (Res.le (ι := Fin k)) :=
  fun a b => inferInstanceAs (Decidable (∀ i, a i ≤ b i))

/-! ## Data -/

inductive Mode
  | up          -- accepts new work
  | suspect     -- keeps its leases until they expire, takes no new work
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

/-- One machine's share of a job. Each part has its own lease, so losing any one machine is seen. -/
structure Part (ι : Type) where
  node : Nat
  demand : Res ι
  deadline : Nat

structure Alloc (ι : Type) where
  spec : Spec ι
  parts : List (Part ι)

structure State (ι : Type) where
  nodes : List (Node ι)
  queue : List (Spec ι)
  alloc : List (Alloc ι)
  /-- Closed jobs: completed or cancelled. -/
  done : List Nat
  clock : Nat

variable {ι : Type}

def State.empty : State ι := ⟨[], [], [], [], 0⟩

def State.ids (s : State ι) : List Nat :=
  s.queue.map (·.id) ++ s.alloc.map (·.spec.id) ++ s.done

def partLoad : List (Part ι) → Nat → Res ι
  | [], _ => Res.zero
  | p :: t, n => if p.node = n then Res.add p.demand (partLoad t n) else partLoad t n

/-- Total granted on node `n`. -/
def load : List (Alloc ι) → Nat → Res ι
  | [], _ => Res.zero
  | a :: t, n => Res.add (partLoad a.parts n) (load t n)

/-- Total granted to one job. -/
def total : List (Part ι) → Res ι
  | [] => Res.zero
  | p :: t => Res.add p.demand (total t)

/-! ## Operations -/

/-- Remove the first element satisfying `p`. -/
def takeBy {α : Type} (p : α → Bool) : List α → Option (α × List α)
  | [] => none
  | x :: xs =>
    if p x then some (x, xs)
    else match takeBy p xs with
      | none => none
      | some (y, r) => some (y, x :: r)

def requeue (a : Alloc ι) : Spec ι := { a.spec with attempts := a.spec.attempts + 1 }

/-- Take back whole jobs. The token advances, so reports from the old attempt are ignored. -/
def evict (s : State ι) (pred : Alloc ι → Bool) : State ι :=
  { s with queue := s.queue ++ (s.alloc.filter pred).map requeue
           alloc := s.alloc.filter (fun a => !pred a) }

def onNode (n : Nat) (a : Alloc ι) : Bool := a.parts.any (fun p => p.node == n)
def expired (now : Nat) (a : Alloc ι) : Bool := a.parts.any (fun p => decide (p.deadline ≤ now))
def isAttempt (jid att : Nat) (a : Alloc ι) : Bool := a.spec.id == jid && a.spec.attempts == att

def setMode (nodes : List (Node ι)) (nid : Nat) (f : Mode → Mode) : List (Node ι) :=
  nodes.map fun nd => if nd.id = nid then { nd with mode := f nd.mode } else nd

def doSubmit (s : State ι) (sp : Spec ι) : State ι :=
  if sp.id ∈ s.ids then s
  else { s with queue := s.queue ++ [{ sp with attempts := 0 }] }

def doLeave (s : State ι) (nid : Nat) : State ι :=
  let s₁ := evict s (onNode nid)
  { s₁ with nodes := s₁.nodes.filter (fun nd => nd.id != nid) }

/-- The worker has just started and is running nothing. Anything recorded on this machine is taken
back, and its capacity is replaced. This is why a fast reboot cannot strand a job. -/
def doJoin (s : State ι) (nd : Node ι) : State ι :=
  let s₁ := doLeave s nd.id
  { s₁ with nodes := nd :: s₁.nodes }

def doOwnerActive (s : State ι) (nid : Nat) : State ι :=
  let s₁ := evict s (onNode nid)
  { s₁ with nodes := setMode s₁.nodes nid (fun _ => Mode.ownerBusy) }

def doOwnerIdle (s : State ι) (nid : Nat) : State ι :=
  { s with nodes := setMode s.nodes nid (fun m => if m = Mode.ownerBusy then Mode.up else m) }

def doSuspect (s : State ι) (nid : Nat) : State ι :=
  { s with nodes := setMode s.nodes nid (fun m => if m = Mode.up then Mode.suspect else m) }

def renewAlloc (nid : Nat) (running : List (Nat × Nat)) (d : Nat) (a : Alloc ι) : Alloc ι :=
  if (a.spec.id, a.spec.attempts) ∈ running then
    { a with parts := a.parts.map fun p => if p.node = nid then { p with deadline := d } else p }
  else a

/-- Heartbeat. It names the attempts it is running as `(job, attempt)`, and only those are renewed. -/
def doRenew (L : Nat) (s : State ι) (nid : Nat) (running : List (Nat × Nat)) : State ι :=
  { s with
    alloc := s.alloc.map (renewAlloc nid running (s.clock + L))
    nodes := setMode s.nodes nid (fun m => if m = Mode.suspect then Mode.up else m) }

/-- The admission check for a proposed allocation. -/
def Admissible (s : State ι) (a : Alloc ι) : Prop :=
  a.parts.isEmpty = false ∧
  Res.le a.spec.demand (total a.parts) ∧
  (∀ p ∈ a.parts, Res.le a.spec.each p.demand) ∧
  (∀ p ∈ a.parts, ∃ nd ∈ s.nodes, nd.id = p.node ∧ nd.mode = Mode.up) ∧
  (∀ nd ∈ s.nodes, Res.le (load (a :: s.alloc) nd.id) nd.cap)

instance [DecidableRel (@Res.le ι)] (s : State ι) (a : Alloc ι) : Decidable (Admissible s a) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

def mkAlloc (sp : Spec ι) (d : Nat) (split : List (Nat × Res ι)) : Alloc ι :=
  ⟨sp, split.map fun x => ⟨x.1, x.2, d⟩⟩

/-- A proposal `(machine, share)` list from an untrusted planner. All parts are placed or none. -/
def doPlace [DecidableRel (@Res.le ι)] (L : Nat) (s : State ι) (jid : Nat)
    (split : List (Nat × Res ι)) : State ι :=
  match takeBy (fun q => q.id == jid) s.queue with
  | none => s
  | some (sp, rest) =>
    if Admissible s (mkAlloc sp (s.clock + L) split) then
      { s with queue := rest, alloc := mkAlloc sp (s.clock + L) split :: s.alloc }
    else s

def doComplete (s : State ι) (jid att : Nat) : State ι :=
  match takeBy (isAttempt jid att) s.alloc with
  | none => s
  | some (_, rest) => { s with alloc := rest, done := jid :: s.done }

/-- The attempt died but the machine is fine. The job goes back to the queue. -/
def doFail (s : State ι) (jid att : Nat) : State ι := evict s (isAttempt jid att)

/-- Close a waiting or running job for good. -/
def doCancel (s : State ι) (jid : Nat) : State ι :=
  if jid ∈ s.queue.map (·.id) ++ s.alloc.map (·.spec.id) then
    { s with queue := s.queue.filter (fun q => q.id != jid)
             alloc := s.alloc.filter (fun a => a.spec.id != jid)
             done := jid :: s.done }
  else s

def doTick (s : State ι) (now : Nat) : State ι :=
  if now ≤ s.clock then s else evict { s with clock := now } (expired now)

inductive Event (ι : Type)
  | submit (sp : Spec ι)
  | cancel (jid : Nat)
  | join (nd : Node ι)
  | leave (nid : Nat)
  | ownerActive (nid : Nat)
  | ownerIdle (nid : Nat)
  | suspect (nid : Nat)
  | renew (nid : Nat) (running : List (Nat × Nat))
  | place (jid : Nat) (split : List (Nat × Res ι))
  | complete (jid att : Nat)
  | fail (jid att : Nat)
  | tick (now : Nat)

def step [DecidableRel (@Res.le ι)] (L : Nat) (s : State ι) : Event ι → State ι
  | .submit sp => doSubmit s sp
  | .cancel j => doCancel s j
  | .join nd => doJoin s nd
  | .leave n => doLeave s n
  | .ownerActive n => doOwnerActive s n
  | .ownerIdle n => doOwnerIdle s n
  | .suspect n => doSuspect s n
  | .renew n r => doRenew L s n r
  | .place j sp => doPlace L s j sp
  | .complete j a => doComplete s j a
  | .fail j a => doFail s j a
  | .tick t => doTick s t

/-! ## Invariants -/

structure Inv (s : State ι) : Prop where
  /-- No machine is granted more than its capacity in any resource kind. -/
  cap : ∀ nd ∈ s.nodes, Res.le (load s.alloc nd.id) nd.cap
  /-- A job is in exactly one place: waiting, running or closed. -/
  ids : s.ids.Nodup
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
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hx, hxs⟩ := hn
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨b, hb', h.symm⟩) hx
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd (List.mem_map.mpr ⟨a, ha', h⟩) hx
      · exact ih hxs ha' hb'

theorem takeBy_some {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α) (r : List α), takeBy p l = some (x, r) →
      p x = true ∧ l.Perm (x :: r) ∧ r.Sublist l
  | [], x, r, h => by simp [takeBy] at h
  | y :: ys, x, r, h => by
    by_cases hp : p y = true
    · simp [takeBy, hp] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp, List.Perm.refl _, List.Sublist.cons _ (List.Sublist.refl _)⟩
    · have hp' : p y = false := by simpa using hp
      simp only [takeBy, hp', Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp at h
      · rename_i z rs heq
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hz, hperm, hsub⟩ := takeBy_some p ys z rs heq
        exact ⟨hz, (List.Perm.cons y hperm).trans (List.Perm.swap z y rs),
               List.Sublist.cons_cons _ hsub⟩

theorem takeBy_none {α : Type} (p : α → Bool) :
    ∀ l : List α, takeBy p l = none ↔ ∀ x ∈ l, p x = false
  | [] => by simp [takeBy]
  | y :: ys => by
    have ih := takeBy_none p ys
    cases hp : p y <;> cases hr : takeBy p ys <;> simp_all [takeBy]

theorem load_sublist (n : Nat) {l₁ l₂ : List (Alloc ι)} (h : l₁.Sublist l₂) :
    Res.le (load l₁ n) (load l₂ n) := by
  induction h with
  | slnil => exact Res.le_refl _
  | cons a _ ih => exact Res.le_trans ih (Res.le_add_left _ _)
  | cons_cons a _ ih => exact Res.add_le_add (Res.le_refl _) ih

theorem partLoad_zero (n : Nat) :
    ∀ l : List (Part ι), (∀ p ∈ l, p.node ≠ n) → partLoad l n = Res.zero
  | [], _ => rfl
  | p :: t, h => by
    simp [partLoad, h p (by simp), partLoad_zero n t (fun q hq => h q (by simp [hq]))]

theorem load_zero (n : Nat) :
    ∀ l : List (Alloc ι), (∀ a ∈ l, ∀ p ∈ a.parts, p.node ≠ n) → load l n = Res.zero
  | [], _ => rfl
  | a :: t, h => by
    simp only [load, partLoad_zero n a.parts (h a (by simp)),
      load_zero n t (fun b hb => h b (by simp [hb]))]
    rfl

theorem partLoad_redate (nid d n : Nat) : ∀ l : List (Part ι),
    partLoad (l.map fun p => if p.node = nid then { p with deadline := d } else p) n = partLoad l n
  | [] => rfl
  | p :: t => by
    have ih := partLoad_redate nid d n t
    by_cases h : p.node = nid <;> simp [partLoad, h, ih]

theorem total_redate (nid d : Nat) : ∀ l : List (Part ι),
    total (l.map fun p => if p.node = nid then { p with deadline := d } else p) = total l
  | [] => rfl
  | p :: t => by
    have ih := total_redate nid d t
    by_cases h : p.node = nid <;> simp [total, h, ih]

theorem renewAlloc_spec (nid : Nat) (r : List (Nat × Nat)) (d : Nat) (a : Alloc ι) :
    (renewAlloc nid r d a).spec = a.spec := by unfold renewAlloc; split <;> rfl

theorem load_renew (nid : Nat) (r : List (Nat × Nat)) (d n : Nat) : ∀ l : List (Alloc ι),
    load (l.map (renewAlloc nid r d)) n = load l n
  | [] => rfl
  | a :: t => by
    have h : partLoad (renewAlloc nid r d a).parts n = partLoad a.parts n := by
      unfold renewAlloc; split
      · exact partLoad_redate nid d n a.parts
      · rfl
    simp only [List.map_cons, load, h, load_renew nid r d n t]

theorem renew_part {nid : Nat} {r : List (Nat × Nat)} {d : Nat} {a : Alloc ι} {p : Part ι}
    (hp : p ∈ (renewAlloc nid r d a).parts) :
    ∃ p' ∈ a.parts, p'.node = p.node ∧ p'.demand = p.demand ∧
      (p.deadline = p'.deadline ∨ p.deadline = d) := by
  unfold renewAlloc at hp
  split at hp
  · obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    refine ⟨p', hp', ?_⟩
    by_cases h : p'.node = nid <;> simp [h]
  · exact ⟨p, hp, rfl, rfl, Or.inl rfl⟩

theorem setMode_ids (nodes : List (Node ι)) (nid : Nat) (f : Mode → Mode) :
    (setMode nodes nid f).map (·.id) = nodes.map (·.id) := by
  unfold setMode
  rw [List.map_map]
  apply List.map_congr_left
  intro nd _
  by_cases h : nd.id = nid <;> simp [h]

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
  intro a ha p hp heq
  have := (List.mem_filter.mp ha).2
  simp only [onNode, Bool.not_eq_true', List.any_eq_false] at this
  exact this p hp (by simp [heq])

/-! ## Every event preserves `Inv` -/

/-- Shrinking the running set, with everything else fixed, is safe. -/
theorem Inv.shrink {s s' : State ι} (h : Inv s) (hn : s'.nodes = s.nodes)
    (ha : s'.alloc.Sublist s.alloc) (hc : s'.clock = s.clock) (hi : s'.ids.Nodup) : Inv s' where
  cap nd hnd := Res.le_trans (load_sublist _ ha) (h.cap nd (hn ▸ hnd))
  ids := hi
  ref a m p hp := by rw [hn]; exact h.ref a (ha.subset m) p hp
  lease a m p hp := by rw [hc]; exact h.lease a (ha.subset m) p hp
  nodes := by rw [hn]; exact h.nodes
  granted a m := h.granted a (ha.subset m)

theorem evict_inv {s : State ι} (h : Inv s) (pred : Alloc ι → Bool) : Inv (evict s pred) :=
  h.shrink rfl List.filter_sublist rfl ((evict_ids s pred).nodup_iff.mpr h.ids)

theorem setMode_inv {s : State ι} (h : Inv s) (nid : Nat) (f : Mode → Mode)
    (hf : (∀ m, m ≠ Mode.ownerBusy → f m ≠ Mode.ownerBusy) ∨ Free s nid) :
    Inv { s with nodes := setMode s.nodes nid f } where
  cap nd hnd := by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hnd
    have := h.cap m hm
    by_cases e : m.id = nid
    · subst e; simpa using this
    · simpa [e] using this
  ids := h.ids
  ref a ha p hp := by
    obtain ⟨nd, hnd, hid, hmode⟩ := h.ref a ha p hp
    refine ⟨_, List.mem_map.mpr ⟨nd, hnd, rfl⟩, ?_, ?_⟩
    · split <;> exact hid
    · by_cases e : nd.id = nid
      · rcases hf with hf | hf
        · simp [e]; exact hf _ hmode
        · exact absurd (hid ▸ e) (hf a ha p hp)
      · simp [e, hmode]
  lease := h.lease
  nodes := by show ((setMode s.nodes nid f).map _).Nodup; rw [setMode_ids]; exact h.nodes
  granted := h.granted

theorem doLeave_inv {s : State ι} (h : Inv s) (nid : Nat) : Inv (doLeave s nid) := by
  have h1 := evict_inv h (onNode nid)
  have hfree := evict_free s nid
  exact {
    cap := fun nd hnd => h1.cap nd (List.mem_filter.mp hnd).1
    ids := h1.ids
    ref := fun a ha p hp => by
      obtain ⟨nd, hnd, hid, hm⟩ := h1.ref a ha p hp
      refine ⟨nd, List.mem_filter.mpr ⟨hnd, ?_⟩, hid, hm⟩
      simp [hid, hfree a ha p hp]
    lease := h1.lease
    nodes := h1.nodes.sublist (List.filter_sublist.map _)
    granted := h1.granted }

theorem doJoin_inv {s : State ι} (h : Inv s) (nd : Node ι) : Inv (doJoin s nd) := by
  have h1 := doLeave_inv h nd.id
  have hfree : Free (doLeave s nd.id) nd.id := evict_free s nd.id
  exact {
    cap := fun m hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · show Res.le (load (doLeave s m.id).alloc m.id) m.cap
        rw [load_zero _ _ hfree]; exact Res.zero_le _
      · exact h1.cap m hm
    ids := h1.ids
    ref := fun a ha p hp => by
      obtain ⟨m, hm, r⟩ := h1.ref a ha p hp
      exact ⟨m, List.mem_cons_of_mem _ hm, r⟩
    lease := h1.lease
    nodes := by
      show (nd.id :: ((doLeave s nd.id).nodes.map (·.id))).Nodup
      refine List.nodup_cons.mpr ⟨?_, h1.nodes⟩
      intro hmem
      obtain ⟨m, hm, e⟩ := List.mem_map.mp hmem
      have := (List.mem_filter.mp hm).2
      simp [e] at this
    granted := h1.granted }

theorem doSubmit_inv {s : State ι} (h : Inv s) (sp : Spec ι) : Inv (doSubmit s sp) := by
  unfold doSubmit
  split
  · exact h
  · rename_i hnot
    refine h.shrink rfl (List.Sublist.refl _) rfl ?_
    have hperm : (State.ids { s with queue := s.queue ++ [{ sp with attempts := 0 }] }).Perm
        (sp.id :: s.ids) := by
      rw [List.perm_iff_count]; intro a
      simp only [State.ids, List.map_append, List.map_cons, List.map_nil, List.count_append,
        List.count_cons, List.count_nil]
      omega
    exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot, h.ids⟩)

theorem doRenew_inv {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L) (nid : Nat)
    (r : List (Nat × Nat)) : Inv (doRenew L s nid r) := by
  have h1 : Inv { s with alloc := s.alloc.map (renewAlloc nid r (s.clock + L)) } := {
    cap := fun nd hnd => by
      show Res.le (load (s.alloc.map _) nd.id) nd.cap
      rw [load_renew]; exact h.cap nd hnd
    ids := by
      have e : (s.alloc.map (renewAlloc nid r (s.clock + L))).map (·.spec.id)
          = s.alloc.map (·.spec.id) := by
        rw [List.map_map]; apply List.map_congr_left; intro a _
        simp [renewAlloc_spec]
      show (s.queue.map (·.id) ++ (s.alloc.map (renewAlloc nid r (s.clock + L))).map (·.spec.id) ++ s.done).Nodup
      rw [e]; exact h.ids
    ref := fun a ha p hp => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨p', hp', hn, _, _⟩ := renew_part hp
      rw [← hn]; exact h.ref b hb p' hp'
    lease := fun a ha p hp => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨p', hp', _, _, hd⟩ := renew_part hp
      show s.clock < p.deadline
      have := h.lease b hb p' hp'
      rcases hd with hd | hd <;> omega
    nodes := h.nodes
    granted := fun a ha => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      obtain ⟨g1, g2, g3⟩ := h.granted b hb
      refine ⟨?_, ?_, ?_⟩
      · unfold renewAlloc; split
        · simpa using g1
        · exact g1
      · rw [renewAlloc_spec]
        unfold renewAlloc; split
        · show Res.le _ (total (b.parts.map _)); rw [total_redate]; exact g2
        · exact g2
      · intro p hp
        obtain ⟨p', hp', _, hd, _⟩ := renew_part hp
        rw [renewAlloc_spec, ← hd]; exact g3 p' hp' }
  exact setMode_inv h1 nid _ (Or.inl (by intro m hm; by_cases e : m = Mode.suspect <;> simp [e, hm]))

theorem doTick_inv {s : State ι} (h : Inv s) (now : Nat) : Inv (doTick s now) := by
  unfold doTick
  split
  · exact h
  · have h1 := evict_inv h (expired now)
    exact {
      cap := h1.cap, ids := h1.ids, ref := h1.ref, nodes := h1.nodes, granted := h1.granted
      lease := fun a ha p hp => by
        have := (List.mem_filter.mp ha).2
        simp only [expired, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at this
        have := this p hp
        show now < p.deadline
        omega }

section ops
variable [DecidableRel (@Res.le ι)]

theorem doPlace_ids (L : Nat) (s : State ι) (jid : Nat) (split : List (Nat × Res ι)) :
    (doPlace L s jid split).ids.Perm s.ids := by
  unfold doPlace
  split
  · exact List.Perm.refl _
  · rename_i sp rest htake
    obtain ⟨_, hperm, _⟩ := takeBy_some _ _ _ _ htake
    split
    · rw [List.perm_iff_count]
      intro a
      have := (hperm.map (fun q : Spec ι => q.id)).count_eq a
      simp only [State.ids, mkAlloc, List.map_cons, List.count_cons, List.count_append] at this ⊢
      omega
    · exact List.Perm.refl _

theorem doPlace_inv {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L) (jid : Nat)
    (split : List (Nat × Res ι)) : Inv (doPlace L s jid split) := by
  unfold doPlace
  split
  · exact h
  · rename_i sp rest htake
    split
    · rename_i hadm
      obtain ⟨g1, g2, g3, g4, g5⟩ := hadm
      exact {
        cap := g5
        ids := by
          have := (doPlace_ids L s jid split).nodup_iff.mpr h.ids
          unfold doPlace at this
          rw [htake] at this
          simpa only [ite_eq_left (show Admissible s _ from ⟨g1, g2, g3, g4, g5⟩)] using this
        ref := fun a ha p hp => by
          rcases List.mem_cons.mp ha with rfl | ha
          · obtain ⟨nd, hnd, hid, hup⟩ := g4 p hp
            exact ⟨nd, hnd, hid, by rw [hup]; simp⟩
          · exact h.ref a ha p hp
        lease := fun a ha p hp => by
          rcases List.mem_cons.mp ha with rfl | ha
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
            show s.clock < s.clock + L
            omega
          · exact h.lease a ha p hp
        nodes := h.nodes
        granted := fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha
          · exact ⟨g1, g2, g3⟩
          · exact h.granted a ha }
    · exact h
end ops

theorem doComplete_ids (s : State ι) (jid att : Nat) : (doComplete s jid att).ids.Perm s.ids := by
  unfold doComplete
  split
  · exact List.Perm.refl _
  · rename_i x rest htake
    obtain ⟨hx, hperm, _⟩ := takeBy_some _ _ _ _ htake
    have hxid : x.spec.id = jid := by simp [isAttempt] at hx; exact hx.1
    rw [List.perm_iff_count]
    intro b
    have := (hperm.map (fun q : Alloc ι => q.spec.id)).count_eq b
    simp only [State.ids, List.map_cons, List.count_cons, List.count_append, hxid] at this ⊢
    omega

theorem doComplete_inv {s : State ι} (h : Inv s) (jid att : Nat) : Inv (doComplete s jid att) := by
  have hids := (doComplete_ids s jid att).nodup_iff.mpr h.ids
  unfold doComplete at hids ⊢
  split
  · exact h
  · rename_i x rest htake
    rw [htake] at hids
    exact h.shrink rfl (takeBy_some _ _ _ _ htake).2.2 rfl hids

theorem doCancel_ids {s : State ι} (h : Inv s) (jid : Nat) : (doCancel s jid).ids.Perm s.ids := by
  unfold doCancel
  split
  · rename_i hmem
    have eq : (s.queue.filter (fun q => q.id != jid)).map (·.id)
        = (s.queue.map (·.id)).filter (· != jid) := by simp [List.filter_map, Function.comp_def]
    have ea : (s.alloc.filter (fun a => a.spec.id != jid)).map (·.spec.id)
        = (s.alloc.map (·.spec.id)).filter (· != jid) := by simp [List.filter_map, Function.comp_def]
    have hn := h.ids
    unfold State.ids at hn ⊢
    simp only [eq, ea]
    have hd : jid ∉ s.done := fun hd => by
      rw [List.nodup_append] at hn; exact hn.2.2 jid hmem jid hd rfl
    rw [List.perm_iff_count]
    intro b
    by_cases hb : b = jid
    · subst hb
      have h1 := (List.nodup_iff_count.mp hn) b
      have h2 : 0 < (s.queue.map (·.id) ++ s.alloc.map (·.spec.id)).count b :=
        List.count_pos_iff.mpr hmem
      have h3 : s.done.count b = 0 := List.count_eq_zero.mpr hd
      simp only [List.count_append, List.count_cons] at h1 h2 ⊢
      have e1 : ((s.queue.map (·.id)).filter (· != b)).count b = 0 :=
        List.count_eq_zero.mpr (by simp)
      have e2 : ((s.alloc.map (·.spec.id)).filter (· != b)).count b = 0 :=
        List.count_eq_zero.mpr (by simp)
      simp [e1, e2, h3]; omega
    · simp only [List.count_append, List.count_cons]
      rw [List.count_filter (by simp [hb]), List.count_filter (by simp [hb])]
      simp [Ne.symm hb]
  · exact List.Perm.refl _

theorem doCancel_inv {s : State ι} (h : Inv s) (jid : Nat) : Inv (doCancel s jid) := by
  have hids := (doCancel_ids h jid).nodup_iff.mpr h.ids
  unfold doCancel at hids ⊢
  split
  · rename_i hm
    rw [ite_eq_left hm] at hids
    exact h.shrink rfl List.filter_sublist rfl hids
  · exact h

section main
variable [DecidableRel (@Res.le ι)]

/-- **Every event preserves every invariant.** -/
theorem step_inv {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L) (e : Event ι) :
    Inv (step L s e) := by
  cases e with
  | submit sp => exact doSubmit_inv h sp
  | cancel j => exact doCancel_inv h j
  | join nd => exact doJoin_inv h nd
  | leave n => exact doLeave_inv h n
  | ownerActive n => exact setMode_inv (evict_inv h _) n _ (Or.inr (evict_free s n))
  | ownerIdle n => exact setMode_inv h n _ (Or.inl (by intro m hm; simp [hm]))
  | suspect n =>
    exact setMode_inv h n _ (Or.inl (by intro m hm; by_cases e : m = Mode.up <;> simp [e, hm]))
  | renew n r => exact doRenew_inv h L hL n r
  | place j sp => exact doPlace_inv h L hL j sp
  | complete j a => exact doComplete_inv h j a
  | fail j a => exact evict_inv h _
  | tick t => exact doTick_inv h t

theorem empty_inv : Inv (State.empty : State ι) := by
  constructor <;> simp [State.empty, State.ids]

/-- States reachable from empty by any sequence of events. -/
inductive Reachable (L : Nat) : State ι → Prop
  | init : Reachable L State.empty
  | step {s : State ι} (e : Event ι) : Reachable L s → Reachable L (Pool.step L s e)

theorem reachable_inv {L : Nat} (hL : 0 < L) {s : State ι} (h : Reachable L s) : Inv s := by
  induction h with
  | init => exact empty_inv
  | step e _ ih => exact step_inv ih L hL e

/-- **No job is lost or invented.** Only `submit` changes the set of known jobs. -/
theorem step_ids {s : State ι} (h : Inv s) (L : Nat) (e : Event ι)
    (he : ∀ sp, e ≠ Event.submit sp) : (step L s e).ids.Perm s.ids := by
  cases e with
  | submit sp => exact absurd rfl (he sp)
  | cancel j => exact doCancel_ids h j
  | join nd => exact evict_ids s _
  | leave n => exact evict_ids s _
  | ownerActive n => exact evict_ids s _
  | ownerIdle n => exact List.Perm.refl _
  | suspect n => exact List.Perm.refl _
  | renew n r =>
    have e : (s.alloc.map (renewAlloc n r (s.clock + L))).map (·.spec.id)
        = s.alloc.map (·.spec.id) := by
      rw [List.map_map]; apply List.map_congr_left; intro a _
      simp [renewAlloc_spec]
    show (s.queue.map (·.id) ++ (s.alloc.map (renewAlloc n r (s.clock + L))).map (·.spec.id) ++ s.done).Perm _
    rw [e]; exact List.Perm.refl _
  | place j sp => exact doPlace_ids L s j sp
  | complete j a => exact doComplete_ids s j a
  | fail j a => exact evict_ids s _
  | tick t =>
    show (doTick s t).ids.Perm s.ids
    unfold doTick; split
    · exact List.Perm.refl _
    · exact evict_ids { s with clock := t } _

/-! ## What that buys -/

/-- **Owner first.** A machine whose owner is active holds no part of any job. -/
theorem owner_busy_holds_nothing {s : State ι} (h : Inv s) {nd : Node ι} (hnd : nd ∈ s.nodes)
    (hb : nd.mode = Mode.ownerBusy) : Free s nd.id := by
  intro a ha p hp heq
  obtain ⟨m, hm, hid, hmode⟩ := h.ref a ha p hp
  have : m = nd := inj_of_nodup_map (fun x : Node ι => x.id) h.nodes hm hnd (by simp [hid, heq])
  subst this; exact hmode hb

theorem partLoad_ge {p : Part ι} : ∀ {l : List (Part ι)}, p ∈ l →
    Res.le p.demand (partLoad l p.node)
  | q :: t, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · simp only [partLoad, ↓reduceIte]; exact Res.le_add_right _ _
    · have ih := partLoad_ge hp
      unfold partLoad; split
      · exact Res.le_trans ih (Res.le_add_left _ _)
      · exact ih

theorem load_ge {a : Alloc ι} (n : Nat) : ∀ {l : List (Alloc ι)}, a ∈ l →
    Res.le (partLoad a.parts n) (load l n)
  | b :: t, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Res.le_add_right _ _
    · exact Res.le_trans (load_ge n ha) (Res.le_add_left _ _)

/-- **Permissions hold.** A job that needs any amount of resource `i` on every machine never has a
part on a machine with none of it, however it was split. With `i` a `local` resource, this says a
job without rent permission never runs on a rented machine. -/
theorem never_on_node_lacking {s : State ι} (h : Inv s) {nd : Node ι} (hnd : nd ∈ s.nodes)
    {i : ι} (h0 : nd.cap i = 0) {a : Alloc ι} (ha : a ∈ s.alloc) (hi : 0 < a.spec.each i) :
    ∀ p ∈ a.parts, p.node ≠ nd.id := by
  intro p hp heq
  have h1 := (h.granted a ha).2.2 p hp i
  have h2 := partLoad_ge hp i
  have h3 := load_ge p.node ha i
  have h4 := h.cap nd hnd i
  rw [heq] at h2 h3
  omega

/-- A closed job is never waiting or running again. -/
theorem closed_never_runs {s : State ι} (h : Inv s) {j : Nat} (hj : j ∈ s.done) :
    j ∉ s.queue.map (·.id) ∧ j ∉ s.alloc.map (·.spec.id) := by
  have hi := h.ids
  unfold State.ids at hi
  rw [List.nodup_append] at hi
  exact ⟨fun hm => hi.2.2 j (List.mem_append_left _ hm) j hj rfl,
         fun hm => hi.2.2 j (List.mem_append_right _ hm) j hj rfl⟩

theorem done_forever (L : Nat) (s : State ι) (e : Event ι) : ∀ j ∈ s.done, j ∈ (step L s e).done := by
  intro j hj
  cases e with
  | submit sp => simp only [step, doSubmit]; split <;> exact hj
  | cancel k => simp only [step, doCancel]; split <;> simp [hj]
  | place k sp =>
    simp only [step, doPlace]; split
    · exact hj
    · split <;> exact hj
  | complete k a => simp only [step, doComplete]; split <;> simp [hj]
  | tick t => simp only [step, doTick]; split <;> exact hj
  | join _ | leave _ | ownerActive _ | ownerIdle _ | suspect _ | renew _ _ | fail _ _ => exact hj

/-- Cancelling closes the job wherever it was. -/
theorem cancel_closes {s : State ι} {j : Nat} (hj : j ∈ s.ids) : j ∈ (doCancel s j).done := by
  unfold doCancel
  split
  · simp
  · rename_i hn
    unfold State.ids at hj
    rcases List.mem_append.mp hj with h | h
    · exact absurd h hn
    · exact h

/-! ### Fencing -/

theorem alloc_unique {s : State ι} (h : Inv s) {a b : Alloc ι} (ha : a ∈ s.alloc) (hb : b ∈ s.alloc)
    (e : a.spec.id = b.spec.id) : a = b := by
  have hi := h.ids
  unfold State.ids at hi
  rw [List.nodup_append, List.nodup_append] at hi
  exact inj_of_nodup_map (fun x : Alloc ι => x.spec.id) hi.1.2.1 ha hb e

theorem isAttempt_false {s : State ι} (h : Inv s) {a₀ : Alloc ι} (ha₀ : a₀ ∈ s.alloc) {att : Nat}
    (hatt : att ≠ a₀.spec.attempts) : ∀ a ∈ s.alloc, isAttempt a₀.spec.id att a = false := by
  intro a ha
  by_cases e : a.spec.id = a₀.spec.id
  · have := alloc_unique h ha ha₀ e
    subst this
    simp [isAttempt, Ne.symm hatt]
  · simp [isAttempt, e]

/-- A completion from an old attempt changes nothing. -/
theorem complete_stale {s : State ι} (h : Inv s) {a₀ : Alloc ι} (ha₀ : a₀ ∈ s.alloc) {att : Nat}
    (hatt : att ≠ a₀.spec.attempts) : doComplete s a₀.spec.id att = s := by
  unfold doComplete
  rw [(takeBy_none _ _).mpr (isAttempt_false h ha₀ hatt)]

/-- A failure report from an old attempt changes nothing. -/
theorem fail_stale {s : State ι} (h : Inv s) {a₀ : Alloc ι} (ha₀ : a₀ ∈ s.alloc) {att : Nat}
    (hatt : att ≠ a₀.spec.attempts) : doFail s a₀.spec.id att = s := by
  have hf := isAttempt_false h ha₀ hatt
  have e1 : s.alloc.filter (isAttempt a₀.spec.id att) = [] :=
    List.filter_eq_nil_iff.mpr (fun a ha => by simp [hf a ha])
  have e2 : s.alloc.filter (fun a => !isAttempt a₀.spec.id att a) = s.alloc :=
    List.filter_eq_self.mpr (fun a ha => by simp [hf a ha])
  unfold doFail evict
  rw [e1, e2]; simp

/-- Delivering a completion twice is the same as once. -/
theorem complete_idem {s : State ι} (h : Inv s) (jid att : Nat) :
    doComplete (doComplete s jid att) jid att = doComplete s jid att := by
  have h' := doComplete_inv h jid att
  by_cases hT : takeBy (isAttempt jid att) s.alloc = none
  · have e : doComplete s jid att = s := by unfold doComplete; rw [hT]
    rw [e, e]
  · have hdone : jid ∈ (doComplete s jid att).done := by
      unfold doComplete; split
      · contradiction
      · simp
    have hnot := (closed_never_runs h' hdone).2
    generalize doComplete s jid att = t at *
    unfold doComplete
    rw [(takeBy_none _ _).mpr]
    intro a ha
    have : a.spec.id ≠ jid := fun e => hnot (List.mem_map.mpr ⟨a, ha, e⟩)
    simp [isAttempt, this]

/-! ### Recovery -/

/-- Whatever takes a job back puts it in the queue with a higher token. -/
theorem evict_requeues (s : State ι) (pred : Alloc ι → Bool) {a : Alloc ι} (ha : a ∈ s.alloc)
    (hp : pred a = true) : requeue a ∈ (evict s pred).queue :=
  List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, hp⟩, rfl⟩)

/-- **A crashed job is recovered even though its machine stays healthy.** However many heartbeats
arrive, from any machines, if none of them lists this attempt then the job is back in the queue at
the first tick past its deadline. -/
theorem unlisted_job_recovered (L : Nat) {a : Alloc ι} {p : Part ι} (hp : p ∈ a.parts) :
    ∀ (beats : List (Nat × List (Nat × Nat))) (s : State ι), a ∈ s.alloc →
      (∀ b ∈ beats, (a.spec.id, a.spec.attempts) ∉ b.2) →
      ∀ now, s.clock < now → p.deadline ≤ now →
        requeue a ∈ (doTick (beats.foldl (fun s b => doRenew L s b.1 b.2) s) now).queue
  | [], s, ha, _, now, hc, hd => by
    show requeue a ∈ (doTick s now).queue
    unfold doTick
    rw [ite_eq_right (by omega)]
    exact evict_requeues _ _ ha (List.any_eq_true.mpr ⟨p, hp, by simpa using hd⟩)
  | b :: bs, s, ha, hb, now, hc, hd => by
    refine unlisted_job_recovered L hp bs (doRenew L s b.1 b.2) ?_
      (fun c hc => hb c (by simp [hc])) now hc hd
    refine List.mem_map.mpr ⟨a, ha, ?_⟩
    unfold renewAlloc
    rw [ite_eq_right (hb b (by simp))]

/-- **A reboot strands nothing.** When a machine joins, every job with a part on it is requeued. -/
theorem join_requeues (s : State ι) (nd : Node ι) {a : Alloc ι} (ha : a ∈ s.alloc)
    {p : Part ι} (hp : p ∈ a.parts) (hn : p.node = nd.id) : requeue a ∈ (doJoin s nd).queue :=
  evict_requeues s _ ha (List.any_eq_true.mpr ⟨p, hp, by simp [hn]⟩)

/-! ## Filling idle machines -/

/-- What a job needs when it runs whole on one machine. -/
def need (q : Spec ι) : Res ι := Res.max q.demand q.each

def Fits (s : State ι) (q : Spec ι) (nd : Node ι) : Prop :=
  Res.le (Res.add (need q) (load s.alloc nd.id)) nd.cap

def placeOn (L : Nat) (s : State ι) (j n : Nat) : State ι :=
  match s.queue.find? (fun q => q.id == j) with
  | none => s
  | some q => doPlace L s j [(n, need q)]

/-- Try machines in the given order until one takes job `j`. -/
def tryJob (L j : Nat) : List Nat → State ι → State ι
  | [], s => s
  | n :: ns, s =>
    if j ∈ (placeOn L s j n).queue.map (·.id) then tryJob L j ns s else placeOn L s j n

/-- The planner's order: jobs most important first, each with its machines most preferred first. -/
def fill (L : Nat) : List (Nat × List Nat) → State ι → State ι
  | [], s => s
  | (j, ns) :: rest, s => fill L rest (tryJob L j ns s)

theorem queue_unique {s : State ι} (h : Inv s) {a b : Spec ι} (ha : a ∈ s.queue) (hb : b ∈ s.queue)
    (e : a.id = b.id) : a = b := by
  have hi := h.ids
  unfold State.ids at hi
  rw [List.nodup_append, List.nodup_append] at hi
  exact inj_of_nodup_map (fun x : Spec ι => x.id) hi.1.1 ha hb e

theorem doPlace_mono (L : Nat) (s : State ι) (j : Nat) (sp : List (Nat × Res ι)) :
    (doPlace L s j sp).nodes = s.nodes ∧ (doPlace L s j sp).queue.Sublist s.queue ∧
    s.alloc.Sublist (doPlace L s j sp).alloc := by
  unfold doPlace
  split
  · exact ⟨rfl, .refl _, .refl _⟩
  · rename_i htake
    split
    · exact ⟨rfl, (takeBy_some _ _ _ _ htake).2.2, List.sublist_cons_self _ _⟩
    · exact ⟨rfl, .refl _, .refl _⟩

theorem placeOn_mono (L : Nat) (s : State ι) (j n : Nat) :
    (placeOn L s j n).nodes = s.nodes ∧ (placeOn L s j n).queue.Sublist s.queue ∧
    s.alloc.Sublist (placeOn L s j n).alloc := by
  unfold placeOn; split
  · exact ⟨rfl, .refl _, .refl _⟩
  · exact doPlace_mono ..

theorem placeOn_inv {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L) (j n : Nat) :
    Inv (placeOn L s j n) := by
  unfold placeOn; split
  · exact h
  · exact doPlace_inv h L hL ..

/-- **A placement that fits is always accepted.** -/
theorem placeOn_accepts (L : Nat) {s : State ι} (h : Inv s) {q : Spec ι} (hq : q ∈ s.queue)
    {nd : Node ι} (hnd : nd ∈ s.nodes) (hup : nd.mode = Mode.up) (hfit : Fits s q nd) :
    q.id ∉ (placeOn L s q.id nd.id).queue.map (·.id) := by
  unfold placeOn
  split
  · rename_i hnone
    have := List.find?_eq_none.mp hnone q hq
    simp at this
  · rename_i q' hsome
    have : q' = q := queue_unique h (List.mem_of_find?_eq_some hsome) hq
      (by simpa using List.find?_some hsome)
    subst this
    unfold doPlace
    split
    · rename_i hnone
      have := (takeBy_none _ _).mp hnone q' hq
      simp at this
    · rename_i sp rest htake
      obtain ⟨hsp, hperm, _⟩ := takeBy_some _ _ _ _ htake
      have : sp = q' := queue_unique h (hperm.symm.subset (by simp)) hq (by simpa using hsp)
      subst this
      have hadm : Admissible s (mkAlloc sp (s.clock + L) [(nd.id, need sp)]) := by
        refine ⟨rfl, ?_, ?_, ?_, ?_⟩
        · intro i; exact Nat.le_max_left _ _
        · intro p hp
          simp [mkAlloc] at hp; subst hp
          intro i; exact Nat.le_max_right _ _
        · intro p hp
          simp [mkAlloc] at hp; subst hp
          exact ⟨nd, hnd, rfl, hup⟩
        · intro m hm
          by_cases e : m.id = nd.id
          · have : m = nd := inj_of_nodup_map (fun x : Node ι => x.id) h.nodes hm hnd e
            subst this
            simpa [load, mkAlloc, partLoad, Res.add_zero, Fits] using hfit
          · have := h.cap m hm
            simpa [load, mkAlloc, partLoad, Ne.symm e, Res.zero_add] using this
      rw [ite_eq_left hadm]
      have hnd' := (hperm.map (fun x : Spec ι => x.id)).nodup_iff.mp (by
        have hi := h.ids
        unfold State.ids at hi
        rw [List.nodup_append, List.nodup_append] at hi
        exact hi.1.1)
      rw [List.map_cons, List.nodup_cons] at hnd'
      exact hnd'.1

theorem tryJob_mono (L j : Nat) : ∀ (ns : List Nat) (s : State ι),
    (tryJob L j ns s).nodes = s.nodes ∧ (tryJob L j ns s).queue.Sublist s.queue ∧
    s.alloc.Sublist (tryJob L j ns s).alloc
  | [], s => ⟨rfl, .refl _, .refl _⟩
  | n :: ns, s => by
    unfold tryJob; split
    · exact tryJob_mono L j ns s
    · exact placeOn_mono L s j n

theorem fill_mono (L : Nat) : ∀ (plan : List (Nat × List Nat)) (s : State ι),
    (fill L plan s).nodes = s.nodes ∧ (fill L plan s).queue.Sublist s.queue ∧
    s.alloc.Sublist (fill L plan s).alloc
  | [], s => ⟨rfl, .refl _, .refl _⟩
  | (j, ns) :: rest, s => by
    have h1 := tryJob_mono L j ns s
    have h2 := fill_mono L rest (tryJob L j ns s)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h1.2.2.trans h2.2.2⟩

theorem tryJob_inv (L : Nat) (hL : 0 < L) (j : Nat) :
    ∀ (ns : List Nat) (s : State ι), Inv s → Inv (tryJob L j ns s)
  | [], _, h => h
  | n :: ns, s, h => by
    unfold tryJob; split
    · exact tryJob_inv L hL j ns s h
    · exact placeOn_inv h L hL j n

/-- Filling is safe for any plan. -/
theorem fill_inv (L : Nat) (hL : 0 < L) :
    ∀ (plan : List (Nat × List Nat)) (s : State ι), Inv s → Inv (fill L plan s)
  | [], _, h => h
  | (j, ns) :: rest, s, h => fill_inv L hL rest _ (tryJob_inv L hL j ns s h)

theorem Fits.anti {s s' : State ι} {q : Spec ι} {nd : Node ι} (ha : s.alloc.Sublist s'.alloc)
    (h : Fits s' q nd) : Fits s q nd :=
  Res.le_trans (Res.add_le_add (Res.le_refl _) (load_sublist _ ha)) h

theorem tryJob_blocked (L j : Nat) {s : State ι} (h : Inv s) :
    ∀ (ns : List Nat), ∀ q ∈ (tryJob L j ns s).queue, q.id = j →
      ∀ nd ∈ s.nodes, nd.id ∈ ns → nd.mode = Mode.up → ¬ Fits (tryJob L j ns s) q nd
  | [], _, _, _, _, _, hmem, _ => by simp at hmem
  | n :: ns, q, hq, hj, nd, hnd, hmem, hup => by
    subst hj
    unfold tryJob at hq ⊢
    by_cases hs : q.id ∈ (placeOn L s q.id n).queue.map (·.id)
    · rw [ite_eq_left hs] at hq ⊢
      rcases List.mem_cons.mp hmem with e | hm
      · intro hf
        have hqs := (tryJob_mono L q.id ns s).2.1.subset hq
        have := placeOn_accepts L h hqs hnd hup (hf.anti (tryJob_mono L q.id ns s).2.2)
        rw [e] at this
        exact this hs
      · exact tryJob_blocked L q.id h ns q hq rfl nd hnd hm hup
    · rw [ite_eq_right hs] at hq
      exact absurd (List.mem_map.mpr ⟨q, hq, rfl⟩) hs

/-- **Nothing usable is left idle.** After filling, any planned job that is still waiting fits on
none of the available machines the planner offered it. -/
theorem fill_leaves_nothing_idle (L : Nat) (hL : 0 < L) :
    ∀ (plan : List (Nat × List Nat)) (s : State ι), Inv s → ∀ x ∈ plan,
      ∀ q ∈ (fill L plan s).queue, q.id = x.1 →
      ∀ nd ∈ s.nodes, nd.id ∈ x.2 → nd.mode = Mode.up → ¬ Fits (fill L plan s) q nd
  | [], _, _, x, hx, _, _, _, _, _, _, _ => by simp at hx
  | (j, ns) :: rest, s, h, x, hx, q, hq, hqx, nd, hnd, hmem, hup => by
    have h1 := tryJob_mono L j ns s
    have h2 := fill_mono L rest (tryJob L j ns s)
    rcases List.mem_cons.mp hx with rfl | hx
    · intro hf
      exact tryJob_blocked L _ h ns q (h2.2.1.subset hq) hqx nd hnd hmem hup (hf.anti h2.2.2)
    · exact fill_leaves_nothing_idle L hL rest _ (tryJob_inv L hL j ns s h) x hx q hq hqx nd
        (by rw [h1.1]; exact hnd) hmem hup

end main
end Pool
