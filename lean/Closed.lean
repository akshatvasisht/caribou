import Order

/-!
# Leaving closed jobs out

The kernel's rules keep every closed job, only so that its number is never used again. Job numbers go
up, so a number no smaller than `next` is new without looking. `step_short` and `fill_short` prove that
every decision is then the same without the closed jobs. A smaller number is refused, not searched for.
-/

namespace Pool
variable {ι : Type}

/-- `s` with these jobs closed before everything it closed itself. -/
def State.after (s : State ι) (d : List Nat) : State ι := { s with done := s.done ++ d }

def State.open (s : State ι) : State ι := { s with done := [] }

theorem open_after (s : State ι) : s.open.after s.done = s := by simp [State.open, State.after]

def isNew (next : Nat) : Event ι → Bool
  | .submit sp => decide (next ≤ sp.id)
  | _ => true

def nextAfter (next : Nat) : Event ι → Nat
  | .submit sp => max next (sp.id + 1)
  | _ => next

variable [DecidableRel (@Res.le ι)]

theorem step_after (L : Nat) (s : State ι) (d : List Nat) (e : Event ι)
    (h : ∀ sp, e = .submit sp → sp.id ∉ d) : step L (s.after d) e = (step L s e).after d := by
  cases e with
  | submit sp =>
    have hm : sp.id ∈ (s.after d).ids ↔ sp.id ∈ s.ids := by
      simp [State.ids, State.after, h sp rfl]
    simp only [step, doSubmit, hm]
    split <;> rfl
  | cancel j => simp only [step, doCancel, State.after]; split <;> simp_all
  | place j sp =>
    simp only [step, doPlace, show (s.after d).queue = s.queue from rfl,
      show (s.after d).clock = s.clock from rfl,
      fun a => propext (show Admissible (s.after d) a ↔ Admissible s a from Iff.rfl)]
    cases takeBy (fun q => q.id == j) s.queue with
    | none => rfl
    | some x => by_cases hc : Admissible s (mkAlloc x.1 (s.clock + L) sp) <;> simp [hc] <;> rfl
  | complete j a =>
    simp only [step, doComplete, State.after]
    cases takeBy (isAttempt j a) s.alloc <;> rfl
  | tick t => by_cases hc : t ≤ s.clock <;> simp [step, doTick, State.after, hc] <;> rfl
  | join _ | leave _ | renew _ _ | fail _ _ => rfl

/-- **Closed jobs can be left out of every event** whose job number is new. -/
theorem step_short (L : Nat) {s : State ι} {next : Nat} (hs : ∀ j ∈ s.ids, j < next) {e : Event ι}
    (he : isNew next e) : step L s e = (step L s.open e).after s.done := by
  rw [← step_after, open_after]
  rintro sp rfl hd
  have := hs sp.id (by simp [State.ids, hd])
  simp [isNew] at he
  omega

/-- Every number in use stays below the next one. -/
theorem step_next (L : Nat) {s : State ι} (h : Inv s) {next : Nat} (hs : ∀ j ∈ s.ids, j < next)
    (e : Event ι) : ∀ j ∈ (step L s e).ids, j < nextAfter next e := by
  intro j hj
  by_cases hsub : ∃ sp, e = .submit sp
  · obtain ⟨sp, rfl⟩ := hsub
    simp only [step, doSubmit] at hj
    simp only [nextAfter]
    split at hj
    · have := hs j hj; omega
    · simp only [State.ids, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton] at hj hs
      rcases hj with ((hj | hj) | hj) | hj
      · have := hs j (.inl (.inl hj)); omega
      · omega
      · have := hs j (.inl (.inr hj)); omega
      · have := hs j (.inr hj); omega
  · have hp := (step_ids h L e (fun sp hsp => hsub ⟨sp, hsp⟩)).subset hj
    have := hs j hp
    cases e <;> first | exact this | exact absurd ⟨_, rfl⟩ hsub

theorem placeOn_after (L : Nat) (s : State ι) (d : List Nat) (j n : Nat) :
    placeOn L (s.after d) j n = (placeOn L s j n).after d := by
  simp only [placeOn, show (s.after d).queue = s.queue from rfl]
  cases s.queue.find? (fun q => q.id == j) with
  | none => rfl
  | some q => exact step_after L s d (.place j _) (by simp)

theorem tryJob_after (L j : Nat) (d : List Nat) : ∀ (ns : List Nat) (s : State ι),
    tryJob L j ns (s.after d) = (tryJob L j ns s).after d
  | [], _ => rfl
  | n :: ns, s => by
    simp only [tryJob, placeOn_after, show ((placeOn L s j n).after d).queue = (placeOn L s j n).queue from rfl]
    split
    · exact tryJob_after L j d ns s
    · rfl

theorem serveAll_after (L : Nat) (f : Facts ι) (k : Option (Nat × Nat)) (d : List Nat) :
    ∀ (asks : List Ask) (ahead : List Wait) (s : State ι),
      serveAll L f k asks ahead (s.after d) =
        ((serveAll L f k asks ahead s).1.after d, (serveAll L f k asks ahead s).2)
  | [], _, _ => rfl
  | a :: rest, ahead, s => by
    have hs : serve L f k (s.after d) a = (serve L f k s a).after d := by
      simp only [serve, show specOf (s.after d) a = specOf s a from rfl]
      cases specOf s a with
      | none => rfl
      | some q => exact tryJob_after L a.job d _ s
    simp only [serveAll, show waits f k ahead (s.after d) a = waits f k ahead s a from rfl, hs]
    split
    · exact serveAll_after L f k d rest _ s
    · exact serveAll_after L f k d rest ahead _

theorem giveUp_after (d : List Nat) : ∀ (asks : List Ask) (s : State ι),
    giveUp (s.after d) asks = (giveUp s asks).after d
  | [], _ => rfl
  | a :: rest, s => by
    show giveUp (doCancel (s.after d) a.job) rest = _
    rw [show doCancel (s.after d) a.job = (doCancel s a.job).after d from
      step_after 0 s d (.cancel a.job) (by simp)]
    exact giveUp_after d rest _

/-- **Closed jobs can be left out when filling.** -/
theorem fill_short (L : Nat) (f : Facts ι) (s : State ι) :
    fill L f s = ((fill L f s.open).1.after s.done, (fill L f s.open).2) := by
  conv => lhs; rw [← open_after s]
  unfold fill kept onlyTried
  rw [giveUp_after]
  exact serveAll_after L _ _ s.done _ _ _

theorem tryJob_ids (L j : Nat) : ∀ (ns : List Nat) (s : State ι), (tryJob L j ns s).ids.Perm s.ids
  | [], _ => .refl _
  | n :: ns, s => by
    simp only [tryJob]; split
    · exact tryJob_ids L j ns s
    · unfold placeOn; split
      · exact .refl _
      · exact doPlace_ids ..

theorem serveAll_ids (L : Nat) (f : Facts ι) (k : Option (Nat × Nat)) :
    ∀ (asks : List Ask) (ahead : List Wait) (s : State ι),
      (serveAll L f k asks ahead s).1.ids.Perm s.ids
  | [], _, _ => .refl _
  | a :: rest, ahead, s => by
    unfold serveAll; split
    · exact serveAll_ids L f k rest _ s
    · refine (serveAll_ids L f k rest ahead _).trans ?_
      unfold serve; split
      · exact .refl _
      · exact tryJob_ids ..

omit [DecidableRel (@Res.le ι)] in
theorem giveUp_ids : ∀ (asks : List Ask) (s : State ι), ∀ j ∈ (giveUp s asks).ids, j ∈ s.ids
  | [], _, _, h => h
  | a :: rest, s, j, h => by
    have := giveUp_ids rest _ j h
    revert this
    show j ∈ (doCancel s a.job).ids → _
    unfold doCancel
    split
    · rename_i hm
      simp only [State.ids, List.mem_append, List.mem_map, List.mem_filter, List.mem_cons] at hm ⊢
      rintro ((⟨x, hx, e⟩ | ⟨x, hx, e⟩) | rfl | hd)
      · exact .inl (.inl ⟨x, hx.1, e⟩)
      · exact .inl (.inr ⟨x, hx.1, e⟩)
      · exact .inl hm
      · exact .inr hd
    · exact id

theorem fill_next (L : Nat) (f : Facts ι) {s : State ι} {next : Nat} (hs : ∀ j ∈ s.ids, j < next) :
    ∀ j ∈ (fill L f s).1.ids, j < next :=
  fun j hj => hs j (giveUp_ids _ s j ((serveAll_ids L _ _ _ _ _).subset hj))

end Pool
