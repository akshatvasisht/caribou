import Kernel
import Perf

/-!
# Who goes next, and where

The caller reports what it has seen. Everything it decides is here, so that no scheduling rule lives
outside the proofs. Jobs are placed one at a time against the state as it is by then, so jobs
arriving together spread out.
-/

set_option autoImplicit false

namespace Pool
variable {ι : Type}

/-- What the caller knows about a waiting job. `since` is when its submitter's last job closed. -/
structure Ask where
  job : Nat
  who : Nat
  since : Nat
  overdue : Bool
  only : Option Nat
  /-- Where its earlier attempts failed or were lost, one entry for each, and when the last one was. -/
  failed : List Nat
  lastFailed : Nat
  /-- Where the same code and command exited with an error and never finished well. -/
  erred : List Nat
  /-- How long the last completed runs of the same command took, for each machine, sorted. -/
  runs : List (Nat × List Nat)

/-- What a machine last reported: how busy it is, and the most a new job may ask of it. -/
structure Seen (ι : Type) where
  node : Nat
  busy : Nat
  free : Res ι

structure Facts (ι : Type) where
  asks : List Ask
  /-- The submitter of each job already placed. -/
  placed : List Nat
  seen : List (Seen ι)
  cores : ι
  gpu : ι
  /-- Loads closer than this count as equal. -/
  step : Nat
  margin : Nat
  now : Nat
  /-- How long a job waits after its first failure. -/
  pause : Nat
  /-- For each machine, how many different jobs in a row could not run there, and when the last was. -/
  trouble : List (Nat × Nat × Nat)
  /-- A machine is avoided for `rest` once this many jobs in a row could not run there. -/
  tooMany : Nat
  rest : Nat

/-! ## Order: submitters take turns -/

/-- Number each job by how many of its submitter's jobs are placed or ahead of it. -/
def turns : List Nat → List Ask → List (Nat × Ask)
  | _, [] => []
  | placed, a :: rest => (placed.count a.who, a) :: turns (a.who :: placed) rest

def before (x y : Nat × Ask) : Bool :=
  decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.since ≤ y.2.since))

/-- `asks` is oldest first, and equal turns stay in that order. -/
def inTurn (f : Facts ι) : List (Nat × Ask) := (turns f.placed f.asks).mergeSort before

theorem turns_jobs : ∀ (asks : List Ask) (placed : List Nat), (turns placed asks).map (·.2) = asks
  | [], _ => rfl
  | a :: rest, placed => by simp [turns, turns_jobs rest]

/-- **Nobody is left out.** -/
theorem inTurn_perm (f : Facts ι) : ((inTurn f).map (·.2)).Perm f.asks := by
  have h := (List.mergeSort_perm (turns f.placed f.asks) before).map (·.2)
  rwa [turns_jobs] at h

/-- **Turns are kept.** Nobody's next job goes ahead of someone who has had fewer turns. -/
theorem inTurn_sorted (f : Facts ι) : (inTurn f).Pairwise fun x y => x.1 ≤ y.1 := by
  have h : (inTurn f).Pairwise (before · ·) := by
    apply List.pairwise_mergeSort
    · intro a b c; simp only [before, decide_eq_true_eq]; omega
    · intro a b; simp only [before, Bool.or_eq_true, decide_eq_true_eq]; omega
  exact h.imp fun {x y} hxy => by simp only [before, decide_eq_true_eq] at hxy; omega

/-! ## Which machines a job may use -/

variable [DecidableRel (@Res.le ι)]

/-- Big enough when empty, and the one asked for if one was. -/
def couldRun (a : Ask) (q : Spec ι) (nd : Node ι) : Bool :=
  decide (Res.le (need q) nd.cap) && (a.only.isNone || a.only == some nd.id)

def wastesGpu (f : Facts ι) (q : Spec ι) (nd : Node ι) : Bool :=
  decide (0 < nd.cap f.gpu) && q.demand f.gpu == 0

def specOf (s : State ι) (a : Ask) : Option (Spec ι) := s.queue.find? (·.id == a.job)

def hasRoom (f : Facts ι) (q : Spec ι) (nd : Node ι) : Bool :=
  f.seen.all fun m => m.node != nd.id || decide (Res.le q.demand m.free)

/-! ### After a failure -/

/-- The wait doubles with each failure, up to 64 times the first. -/
def wait (pause : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pause * 2 ^ min n 6

def pausing (f : Facts ι) (a : Ask) : Bool :=
  decide (f.now < a.lastFailed + wait f.pause a.failed.length)

def resting (f : Facts ι) (n : Nat) : Bool :=
  f.trouble.any fun (m, jobs, last) => m == n && decide (f.tooMany ≤ jobs ∧ f.now < last + f.rest)

def doubtful (f : Facts ι) (a : Ask) (nd : Node ι) : Bool :=
  a.failed.contains nd.id || a.erred.contains nd.id || resting f nd.id

def canTake (f : Facts ι) (a : Ask) (q : Spec ι) (nd : Node ι) : Bool :=
  nd.mode == .up && couldRun a q nd && hasRoom f q nd

/-- Open to this job, and not doubtful unless every machine open to it is. -/
def suits (f : Facts ι) (nodes : List (Node ι)) (a : Ask) (q : Spec ι) (nd : Node ι) : Bool :=
  canTake f a q nd && (!doubtful f a nd || !nodes.any fun m => canTake f a q m && !doubtful f a m)

theorem suits_open {f : Facts ι} {nodes : List (Node ι)} {a : Ask} {q : Spec ι} {nd : Node ι}
    (h : suits f nodes a q nd = true) : canTake f a q nd = true := by
  simp only [suits, Bool.and_eq_true] at h; exact h.1

/-- **No job waits for ever because of its failures.** -/
theorem wait_le (pause n : Nat) : wait pause n ≤ pause * 64 := by
  cases n with
  | zero => simp [wait]
  | succ n =>
    have : 2 ^ min n 6 ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right n 6)
    exact Nat.mul_le_mul_left _ this

/-- The oldest overdue job that some machine can run, and the machine kept clear for it. -/
def promise (f : Facts ι) (s : State ι) : Option (Nat × Nat) :=
  f.asks.findSome? fun a => do
    guard (a.overdue && !pausing f a)
    let q ← specOf s a
    let kept := s.nodes.filter fun nd => nd.mode == .up && couldRun a q nd
    let trusted := kept.filter (!doubtful f a ·)
    let able := if trusted.isEmpty then kept else trusted
    let nd ← (able.find? (!wastesGpu f q ·)).or able.head?
    return (a.job, nd.id)

/-- `kept` is the promise. -/
def able (f : Facts ι) (kept : Option (Nat × Nat)) (nodes : List (Node ι)) (a : Ask) (q : Spec ι) :
    List (Node ι) :=
  nodes.filter fun nd => suits f nodes a q nd && !pausing f a &&
    kept.all fun (j, m) => m != nd.id || j == a.job

/-- **A promised machine takes no other work,** so an overdue job cannot be starved. -/
theorem promised_is_kept {f : Facts ι} {j m : Nat} {nodes : List (Node ι)} {a : Ask} {q : Spec ι}
    {nd : Node ι} (h : nd ∈ able f (some (j, m)) nodes a q) (hm : nd.id = m) : a.job = j := by
  simp [able] at h
  rcases h.2.2 with h | h
  · exact absurd hm.symm h
  · exact h.symm

/-- **A job goes only where it was allowed to,** and never where outside work has left no room. -/
theorem able_allowed {f : Facts ι} {k : Option (Nat × Nat)} {nodes : List (Node ι)} {a : Ask}
    {q : Spec ι} {nd : Node ι} (h : nd ∈ able f k nodes a q) :
    (∀ n, a.only = some n → nd.id = n) ∧
    ∀ m ∈ f.seen, m.node = nd.id → Res.le q.demand m.free := by
  simp only [able, List.mem_filter, Bool.and_eq_true] at h
  have ho := suits_open h.2.1.1
  simp only [canTake, couldRun, hasRoom, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at ho
  refine ⟨fun n hn => ?_, fun m hm e => ?_⟩
  · have := ho.1.2.2
    simp [hn] at this
    exact this.symm
  · have := ho.2 m hm
    simpa [e] using this

/-- **A doubtful machine is the last resort:** it is used only if every machine open to the job is. -/
theorem doubt_is_kept {f : Facts ι} {k : Option (Nat × Nat)} {nodes : List (Node ι)} {a : Ask}
    {q : Spec ι} {nd : Node ι} (h : nd ∈ able f k nodes a q) (hd : doubtful f a nd = true) :
    ∀ m ∈ nodes, canTake f a q m = true → doubtful f a m = true := by
  intro m hm ho
  simp only [able, suits, List.mem_filter, Bool.and_eq_true] at h
  have := h.2.1.1.2
  simp only [hd, Bool.not_true, Bool.false_or, Bool.not_eq_true', List.any_eq_false] at this
  simpa [ho] using this m hm

/-- **Doubt never strands a job.** If any machine is open to it, some machine will have it. -/
theorem never_stranded {f : Facts ι} {nodes : List (Node ι)} {a : Ask} {q : Spec ι} {nd : Node ι}
    (hm : nd ∈ nodes) (ho : canTake f a q nd = true) (hp : pausing f a = false) :
    able f none nodes a q ≠ [] := by
  intro he
  have none_of : ∀ m ∈ nodes, suits f nodes a q m = false := by
    intro m hm
    have := List.filter_eq_nil_iff.mp he m hm
    simpa [hp] using this
  have hall : ∀ m ∈ nodes, canTake f a q m = true → doubtful f a m = true := by
    intro m hm ho
    have := none_of m hm
    simp only [suits, ho, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false'] at this
    exact this.1
  have := none_of nd hm
  simp only [suits, ho, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', List.any_eq_true,
    Bool.and_eq_true, Bool.not_eq_true'] at this
  obtain ⟨m, hmem, hom, hd⟩ := this.2
  simp [hall m hmem hom] at hd

/-! ## Which of those machines is best -/

/-- The larger of what the machine reported and what is booked on it, in steps. -/
def level (f : Facts ι) (s : State ι) (nd : Node ι) : Nat :=
  let reported := (f.seen.find? (·.node == nd.id)).elim 0 (·.busy)
  Nat.max reported (load s.alloc nd.id f.cores * 100 / nd.cap f.cores) / f.step

/-- A machine with a GPU comes last for a job that needs none. Then the least busy comes first. -/
def nicer (f : Facts ι) (s : State ι) (q : Spec ι) (x y : Node ι) : Bool :=
  let gpu (nd : Node ι) := (wastesGpu f q nd).toNat
  decide (gpu x < gpu y ∨ (gpu x = gpu y ∧ level f s x ≤ level f s y))

def ranked (f : Facts ι) (s : State ι) (q : Spec ι) (nodes : List (Node ι)) : List (Node ι) :=
  nodes.mergeSort (nicer f s q)

omit [DecidableRel (@Res.le ι)] in
theorem ranked_sorted (f : Facts ι) (s : State ι) (q : Spec ι) (nodes : List (Node ι)) :
    (ranked f s q nodes).Pairwise (nicer f s q · ·) := by
  apply List.pairwise_mergeSort
  · intro a b c; simp only [nicer, decide_eq_true_eq]; omega
  · intro a b; simp only [nicer, Bool.or_eq_true, decide_eq_true_eq]; omega

/-- Times are sorted, so this is the median. -/
def median (times : List Nat) : Nat := times.getD (times.length / 2) 0

/-- The percentage by which `p` over `q` can mislead a choice, as `Plan.pick_never_worse` needs. -/
def cover (p q : Nat) : Nat := (100 * p * p + q * q - 1) / (q * q)

/-- How far runs strayed from their median, and never less than the margin set. -/
def marginFor (m : Nat) (times : List Nat) : Nat :=
  let mid := Nat.max 1 (median times)
  let least := Nat.max 1 (times.headD 0)
  Nat.max m (Nat.max (cover (times.getLastD 0) mid) (cover mid least) - 100)

/-- **The margin is enough** for the choice to be no slower than the least busy machine, when runs
stray no further than they did. -/
theorem cover_enough {p q : Nat} (hq : 0 < q) : p * p * 100 ≤ q * q * (100 + (cover p q - 100)) := by
  have hqq : 0 < q * q := Nat.mul_pos hq hq
  have h1 : 100 * p * p ≤ q * q * cover p q := by
    unfold cover
    have hd := Nat.div_add_mod (100 * p * p + q * q - 1) (q * q)
    have hm := Nat.mod_lt (100 * p * p + q * q - 1) hqq
    omega
  have h2 : cover p q ≤ 100 + (cover p q - 100) := by omega
  have h3 := Nat.mul_le_mul_left (q * q) h2
  have h4 : p * p * 100 = 100 * p * p := by grind
  omega

/-- The machine to try first: the least busy one with room, unless past runs say another finishes
sooner by more than the margin. One never tried is only tried when it is the least busy. -/
def favourite (f : Facts ι) (s : State ι) (a : Ask) (q : Spec ι)
    (nodes : List (Node ι)) : Option (Node ι) :=
  let free := nodes.filter fun nd => decide (Res.le (Res.add (need q) (load s.alloc nd.id)) nd.cap)
  let past (nd : Node ι) := ((a.runs.find? (·.1 == nd.id)).elim [] (·.2))
  match free with
  | [] => none
  | nd :: _ =>
    if past nd = [] then some nd else
    let timed := free.filter fun nd => !(past nd).isEmpty
    let margin := timed.foldl (fun m nd => marginFor m (past nd)) f.margin
    Plan.pick margin (fun nd => median (past nd)) timed

def arrange (f : Facts ι) (kept : Option (Nat × Nat)) (s : State ι) (a : Ask) (q : Spec ι) :
    List Nat :=
  let nodes := ranked f s q (able f kept s.nodes a q)
  ((favourite f s a q nodes).toList ++ nodes).map (·.id)

theorem favourite_mem {f : Facts ι} {s : State ι} {a : Ask} {q : Spec ι} {nodes : List (Node ι)}
    {nd : Node ι} (h : favourite f s a q nodes = some nd) : nd ∈ nodes := by
  unfold favourite at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i x xs hfree
    split at h
    · have hx : x ∈ x :: xs := List.mem_cons_self
      rw [← hfree] at hx
      simp only [Option.some.injEq] at h
      exact h ▸ (List.mem_filter.mp hx).1
    · have := (List.mem_filter.mp (Plan.pick_mem h)).1
      exact (List.mem_filter.mp this).1

/-- **Ranking changes the order and nothing else.** -/
theorem mem_arrange {f : Facts ι} {k : Option (Nat × Nat)} {s : State ι} {a : Ask} {q : Spec ι}
    {n : Nat} : n ∈ arrange f k s a q ↔ ∃ nd ∈ able f k s.nodes a q, nd.id = n := by
  have hperm := List.mergeSort_perm (able f k s.nodes a q) (nicer f s q)
  constructor
  · intro h
    obtain ⟨nd, hnd, e⟩ := List.mem_map.mp h
    refine ⟨nd, hperm.subset ?_, e⟩
    rcases List.mem_append.mp hnd with h | h
    · exact favourite_mem (Option.mem_toList.mp h)
    · exact h
  · rintro ⟨nd, hnd, e⟩
    exact List.mem_map.mpr ⟨nd, List.mem_append_right _ (hperm.symm.subset hnd), e⟩

/-! ## Filling -/

def serve (L : Nat) (f : Facts ι) (kept : Option (Nat × Nat)) (s : State ι) (a : Ask) : State ι :=
  match specOf s a with
  | none => s
  | some q => tryJob L a.job (arrange f kept s a q) s

def serveAll (L : Nat) (f : Facts ι) (kept : Option (Nat × Nat)) : List Ask → State ι → State ι
  | [], s => s
  | a :: rest, s => serveAll L f kept rest (serve L f kept s a)

def fill (L : Nat) (f : Facts ι) (s : State ι) : State ι :=
  serveAll L f (promise f s) ((inTurn f).map (·.2)) s

/-- Waiting jobs that no machine here could run even when empty. -/
def tooBig (f : Facts ι) (s : State ι) : List Nat :=
  if s.nodes.isEmpty then [] else
  (f.asks.filter fun a => (specOf s a).any fun q => s.nodes.all fun nd => !couldRun a q nd).map (·.job)

theorem serve_mono (L : Nat) (f : Facts ι) (k : Option (Nat × Nat)) (s : State ι) (a : Ask) :
    (serve L f k s a).nodes = s.nodes ∧ (serve L f k s a).queue.Sublist s.queue ∧
    s.alloc.Sublist (serve L f k s a).alloc := by
  unfold serve; split
  · exact ⟨rfl, .refl _, .refl _⟩
  · exact tryJob_mono ..

theorem serveAll_mono (L : Nat) (f : Facts ι) (k : Option (Nat × Nat)) :
    ∀ (asks : List Ask) (s : State ι), (serveAll L f k asks s).nodes = s.nodes ∧
      (serveAll L f k asks s).queue.Sublist s.queue ∧ s.alloc.Sublist (serveAll L f k asks s).alloc
  | [], _ => ⟨rfl, .refl _, .refl _⟩
  | a :: rest, s => by
    have h1 := serve_mono L f k s a
    have h2 := serveAll_mono L f k rest (serve L f k s a)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h1.2.2.trans h2.2.2⟩

theorem serve_inv {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L) (f : Facts ι)
    (k : Option (Nat × Nat)) (a : Ask) : Inv (serve L f k s a) := by
  unfold serve; split
  · exact h
  · exact tryJob_inv L hL _ _ s h

theorem serveAll_inv (L : Nat) (hL : 0 < L) (f : Facts ι) (k : Option (Nat × Nat)) :
    ∀ (asks : List Ask) (s : State ι), Inv s → Inv (serveAll L f k asks s)
  | [], _, h => h
  | a :: rest, _, h => serveAll_inv L hL f k rest _ (serve_inv h L hL f k a)

/-- Filling is safe whatever the caller reports. -/
theorem fill_inv {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L) (f : Facts ι) :
    Inv (fill L f s) := serveAll_inv L hL f _ _ s h

theorem serveAll_leaves_nothing_idle (L : Nat) (hL : 0 < L) (f : Facts ι) (k : Option (Nat × Nat)) :
    ∀ (asks : List Ask) (s : State ι), Inv s → ∀ a ∈ asks,
      ∀ q ∈ (serveAll L f k asks s).queue, q.id = a.job →
      ∀ nd ∈ able f k s.nodes a q, ¬ Fits (serveAll L f k asks s) q nd
  | [], _, _, _, ha, _, _, _, _, _ => by simp at ha
  | b :: rest, s, h, a, ha, q, hq, hqa, nd, hnd => by
    have h1 := serve_mono L f k s b
    have h2 := serveAll_mono L f k rest (serve L f k s b)
    rcases List.mem_cons.mp ha with rfl | ha
    · intro hf
      have hq1 := h2.2.1.subset hq
      have hqs := h1.2.1.subset hq1
      have hspec : specOf s a = some q := by
        unfold specOf
        cases hfind : s.queue.find? (·.id == a.job) with
        | none =>
          have := List.find?_eq_none.mp hfind q hqs
          simp [hqa] at this
        | some q' =>
          have e : q'.id = a.job := by simpa using List.find?_some hfind
          rw [queue_unique h (List.mem_of_find?_eq_some hfind) hqs (e.trans hqa.symm)]
      have hserve : serve L f k s a = tryJob L a.job (arrange f k s a q) s := by
        unfold serve; rw [hspec]
      rw [hserve] at hq1
      have hup : nd.mode = Mode.up := by
        have := (List.mem_filter.mp hnd).2
        simp only [Bool.and_eq_true] at this
        have := suits_open this.1.1
        simp only [canTake, Bool.and_eq_true] at this
        exact eq_of_beq this.1.1
      refine tryJob_blocked L a.job h _ q hq1 hqa nd (List.mem_filter.mp hnd).1
        (mem_arrange.mpr ⟨nd, hnd, rfl⟩) hup ?_
      rw [← hserve]
      exact hf.anti h2.2.2
    · exact serveAll_leaves_nothing_idle L hL f k rest _ (serve_inv h L hL f k b) a ha q hq hqa nd
        (by rw [h1.1]; exact hnd)

/-- **Nothing usable is left idle.** After filling, a job still waiting fits on none of the
machines it may use. -/
theorem fill_leaves_nothing_idle {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L) (f : Facts ι)
    {a : Ask} (ha : a ∈ f.asks) {q : Spec ι} (hq : q ∈ (fill L f s).queue) (hqa : q.id = a.job)
    {nd : Node ι} (hnd : nd ∈ able f (promise f s) s.nodes a q) : ¬ Fits (fill L f s) q nd :=
  serveAll_leaves_nothing_idle L hL f _ _ s h a ((inTurn_perm f).symm.subset ha) q hq hqa nd hnd

end Pool
