import Kernel

/-!
# Who goes next, and where

The caller reports what it has seen. Everything it decides is here, so that no scheduling rule lives
outside the proofs. Jobs are placed one at a time against the state as it is by then, so jobs
arriving together spread out.
-/

set_option autoImplicit false

namespace Pool
variable {ι : Type}

/-- One attempt that did not end by itself: it could not run or was killed, or its machine was lost. -/
structure Failure where
  node : Nat
  time : Nat
  lost : Bool

/-- What the caller knows about a waiting job. `since` is when its submitter's last job closed. -/
structure Ask where
  job : Nat
  who : Nat
  since : Nat
  submitted : Nat
  only : Option Nat
  failures : List Failure
  /-- Where the same code and command exited with an error and never finished well. -/
  erred : List Nat
  /-- How long the last completed runs of the same command took, sorted, for each machine it was tried
  on. -/
  runs : List (Nat × List Nat)

/-- A placed job: whose it is, when it was placed, and `Ask.runs` for the machine it is on. -/
structure Going where
  job : Nat
  who : Nat
  placed : Nat
  runs : List Nat

/-- How long ago a machine was heard from, or the caller started if that is later, and what the machine
last measured, if it has. -/
structure Seen where
  node : Nat
  quiet : Nat
  busy : Nat
  ram : Option Nat
  disk : Option Nat

structure Facts (ι : Type) where
  asks : List Ask
  going : List Going
  seen : List Seen
  /-- For each machine, how many different jobs in a row could not run there, and when the last was. -/
  trouble : List (Nat × Nat × Nat)
  cores : ι
  gpu : ι
  ram : ι
  now : Nat
  /-- Loads closer than this count as equal. -/
  step : Nat
  /-- A machine quiet for longer gets no new work. -/
  silence : Nat
  leastDisk : Nat
  /-- How long a job waits before one machine is kept clear for it. -/
  patience : Nat
  /-- How long a job waits after its first failure. -/
  pause : Nat
  /-- A job that failed this often is given up, and a machine where this many jobs in a row could not
  run is avoided for `rest`. -/
  tooMany : Nat
  mostLost : Nat
  rest : Nat

/-! ## Order: submitters take turns -/

/-- Number each job by how many of its submitter's jobs are placed or ahead of it. -/
def turns : List Nat → List Ask → List (Nat × Ask)
  | _, [] => []
  | placed, a :: rest => (placed.count a.who, a) :: turns (a.who :: placed) rest

def before (x y : Nat × Ask) : Bool :=
  decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.since ≤ y.2.since))

/-- Times are sorted, so this is the median. -/
def median (times : List Nat) : Nat := times.getD (times.length / 2) 0

/-- How long a job usually takes where it is fastest. One with no past runs counts as short, so that its
time becomes known. -/
def usual (a : Ask) : Nat :=
  (((a.runs.map (·.2)).filter (!·.isEmpty)).map median).min?.getD 0

/-- A submitter's own jobs go shortest first, so that few wait for a long one. `asks` is oldest first,
and equals stay in that order. -/
def inTurn (f : Facts ι) : List (Nat × Ask) :=
  (turns (f.going.map (·.who)) (f.asks.mergeSort fun x y => decide (usual x ≤ usual y))).mergeSort before

theorem turns_jobs : ∀ (asks : List Ask) (placed : List Nat), (turns placed asks).map (·.2) = asks
  | [], _ => rfl
  | a :: rest, placed => by simp [turns, turns_jobs rest]

/-- **Nobody is left out.** -/
theorem inTurn_perm (f : Facts ι) : ((inTurn f).map (·.2)).Perm f.asks := by
  refine ((List.mergeSort_perm _ before).map (·.2)).trans ?_
  rw [turns_jobs]
  exact List.mergeSort_perm _ _

/-- **Turns are kept.** Nobody's next job goes ahead of someone who has had fewer turns. -/
theorem inTurn_sorted (f : Facts ι) : (inTurn f).Pairwise fun x y => x.1 ≤ y.1 := by
  have h : (inTurn f).Pairwise (before · ·) := by
    apply List.pairwise_mergeSort
    · intro a b c; simp only [before, decide_eq_true_eq]; omega
    · intro a b; simp only [before, Bool.or_eq_true, decide_eq_true_eq]; omega
  exact h.imp fun {x y} hxy => by simp only [before, decide_eq_true_eq] at hxy; omega

/-! ## What to book -/

/-- What is known about a new job: what its submitter gave, the least to book where nothing was given, and
what past runs used. -/
structure Wish (ι : Type) where
  given : ι → Option Nat
  least : Res ι
  learned : Res ι
  each : Res ι
  only : Option Nat

/-- What was learned counts only as far as a machine has it. -/
def Wish.upTo (w : Wish ι) (cap : Res ι) : Res ι := fun i =>
  (w.given i).getD (Nat.max (w.least i) (Nat.min (w.learned i) (cap i)))

def mayUse (only : Option Nat) (nd : Node ι) : Bool := only.isNone || only == some nd.id

/-- The machine that allows the most memory, since running out of it ends a job. -/
def bookFor [DecidableRel (@Res.le ι)] (ram cores : ι) (w : Wish ι) (nodes : List (Node ι)) :
    Option (Node ι) :=
  let able := nodes.filter fun nd => mayUse w.only nd && decide (Res.le (Res.max (w.upTo nd.cap) w.each) nd.cap)
  let more (x y : Node ι) := let (x, y) := (w.upTo x.cap, w.upTo y.cap)
    decide (y ram < x ram ∨ (y ram = x ram ∧ y cores ≤ x cores))
  (able.mergeSort more).head?

def book [DecidableRel (@Res.le ι)] (ram cores : ι) (w : Wish ι) (nodes : List (Node ι)) : Res ι :=
  w.upTo ((bookFor ram cores w nodes).elim Res.zero (·.cap))

/-- **The submitter's word is final.** -/
theorem book_given [DecidableRel (@Res.le ι)] {ram cores i : ι} {w : Wish ι} {nodes : List (Node ι)}
    {n : Nat} (h : w.given i = some n) : book ram cores w nodes i = n := by
  simp [book, Wish.upTo, h]

theorem book_least [DecidableRel (@Res.le ι)] {ram cores i : ι} {w : Wish ι} {nodes : List (Node ι)}
    (h : w.given i = none) : w.least i ≤ book ram cores w nodes i := by
  simp only [book, Wish.upTo, h, Option.getD_none]; exact Nat.le_max_left _ _

/-- **What was learned never makes a job too big.** If a machine could run it with nothing learned, one can
run it with what is booked. -/
theorem book_fits [DecidableRel (@Res.le ι)] {ram cores : ι} {w : Wish ι} {nodes : List (Node ι)}
    {nd : Node ι} (hn : nd ∈ nodes) (hu : mayUse w.only nd = true)
    (h : Res.le (Res.max (w.upTo Res.zero) w.each) nd.cap) :
    ∃ m ∈ nodes, mayUse w.only m = true ∧ Res.le (Res.max (book ram cores w nodes) w.each) m.cap := by
  cases hb : bookFor ram cores w nodes with
  | none => exact ⟨nd, hn, hu, by simpa [book, hb] using h⟩
  | some m =>
    have hm := List.mem_filter.mp ((List.mergeSort_perm _ _).subset (List.mem_of_head? hb))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact ⟨m, hm.1, hm.2.1, by simpa [book, hb] using hm.2.2⟩

/-! ## Which machines a job may use -/

variable [DecidableRel (@Res.le ι)]

/-- Big enough when empty, and the one asked for if one was. -/
def couldRun (a : Ask) (q : Spec ι) (nd : Node ι) : Bool :=
  decide (Res.le (need q) nd.cap) && mayUse a.only nd

def wastesGpu (f : Facts ι) (q : Spec ι) (nd : Node ι) : Bool :=
  decide (0 < nd.cap f.gpu) && q.demand f.gpu == 0

def specOf (s : State ι) (a : Ask) : Option (Spec ι) := s.queue.find? (·.id == a.job)

def answers (f : Facts ι) (nd : Node ι) : Bool :=
  f.seen.any fun m => m.node == nd.id && decide (m.quiet ≤ f.silence)

/-- Its owner is away, and it was heard from not long ago. -/
def ready (f : Facts ι) (nd : Node ι) : Bool := nd.mode == .up && answers f nd

/-- What a machine measured last leaves room for this job. -/
def hasRoom (f : Facts ι) (q : Spec ι) (nd : Node ι) : Bool :=
  f.seen.all fun m => m.node != nd.id ||
    (m.ram.all (decide <| q.demand f.ram ≤ ·) && m.disk.all (decide <| f.leastDisk ≤ ·))

def overdue (f : Facts ι) (a : Ask) : Bool := decide (a.submitted + f.patience ≤ f.now)

/-! ### After a failure -/

/-- The wait doubles with each failure, up to 64 times the first. -/
def wait (pause : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pause * 2 ^ min n 6

def pausing (f : Facts ι) (a : Ask) : Bool :=
  let last := (a.failures.map (·.time)).foldl max 0
  decide (f.now < last + wait f.pause a.failures.length)

/-- It failed too often, or it was on too many machines when they were lost. -/
def gaveUp (f : Facts ι) (a : Ask) : Bool :=
  let (lost, failed) := a.failures.partition (·.lost)
  decide (f.tooMany ≤ failed.length ∨ f.mostLost ≤ lost.length)

def resting (f : Facts ι) (n : Nat) : Bool :=
  f.trouble.any fun (m, jobs, last) => m == n && decide (f.tooMany ≤ jobs ∧ f.now < last + f.rest)

def doubtful (f : Facts ι) (a : Ask) (nd : Node ι) : Bool :=
  a.failures.any (·.node == nd.id) || a.erred.contains nd.id || resting f nd.id

def canTake (f : Facts ι) (a : Ask) (q : Spec ι) (nd : Node ι) : Bool :=
  ready f nd && couldRun a q nd && hasRoom f q nd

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
    guard (overdue f a && !pausing f a)
    let q ← specOf s a
    let kept := s.nodes.filter fun nd => ready f nd && couldRun a q nd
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

/-- **A job goes only where it was allowed to,** to a machine that still answers, and never where outside
work has left too little memory or disk. -/
theorem able_allowed {f : Facts ι} {k : Option (Nat × Nat)} {nodes : List (Node ι)} {a : Ask}
    {q : Spec ι} {nd : Node ι} (h : nd ∈ able f k nodes a q) :
    (∀ n, a.only = some n → nd.id = n) ∧ (∃ m ∈ f.seen, m.node = nd.id ∧ m.quiet ≤ f.silence) ∧
    ∀ m ∈ f.seen, m.node = nd.id →
      (∀ ram, m.ram = some ram → q.demand f.ram ≤ ram) ∧ ∀ disk, m.disk = some disk → f.leastDisk ≤ disk := by
  simp only [able, List.mem_filter, Bool.and_eq_true] at h
  have ho := suits_open h.2.1.1
  simp only [canTake, ready, answers, couldRun, mayUse, hasRoom, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at ho
  obtain ⟨m, hm, he, hq⟩ := ho.1.1.2
  refine ⟨fun n hn => ?_, ⟨m, hm, by simpa using he, hq⟩, fun m hm e => ?_⟩
  · have := ho.1.2.2
    simp [hn] at this
    exact this.symm
  · have := ho.2 m hm
    simp only [e, bne_self_eq_false, Bool.false_eq_true, false_or, Option.all_eq_true,
      decide_eq_true_eq] at this
    exact this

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

def past (a : Ask) (nd : Node ι) : List Nat := (a.runs.find? (·.1 == nd.id)).elim [] (·.2)

/-- The command has not run there, so nobody knows how fast it would be. -/
def untried (a : Ask) (nd : Node ι) : Bool := a.runs.all (·.1 != nd.id)

/-- The machine to try first: the one with room where past runs were shortest, else the least busy. Of
machines as busy as that one, one never tried comes first, or a command that ran on one idle machine would
never learn that another is faster. -/
def favourite (f : Facts ι) (s : State ι) (a : Ask) (q : Spec ι)
    (nodes : List (Node ι)) : Option (Node ι) :=
  let free := nodes.filter fun nd => decide (Res.le (Res.add (need q) (load s.alloc nd.id)) nd.cap)
  let timed := free.filter fun nd => !(past a nd).isEmpty
  (free.find? fun nd => untried a nd && free.head?.any (nicer f s q nd ·)).or
    ((timed.minOn? fun nd => median (past a nd)).or free.head?)

/-- The machines to try, in order, of those `may` allows. -/
def arrange (f : Facts ι) (kept : Option (Nat × Nat)) (may : Node ι → Bool) (s : State ι) (a : Ask)
    (q : Spec ι) : List Nat :=
  let nodes := ranked f s q ((able f kept s.nodes a q).filter may)
  ((favourite f s a q nodes).toList ++ nodes).map (·.id)

theorem favourite_mem {f : Facts ι} {s : State ι} {a : Ask} {q : Spec ι} {nodes : List (Node ι)}
    {nd : Node ι} (h : favourite f s a q nodes = some nd) : nd ∈ nodes := by
  simp only [favourite, Option.or_eq_some_iff] at h
  rcases h with h | ⟨_, h | ⟨_, h⟩⟩
  · exact (List.mem_filter.mp (List.mem_of_find?_eq_some h)).1
  · exact (List.mem_filter.mp (List.mem_filter.mp (List.minOn?_mem h)).1).1
  · exact (List.mem_filter.mp (List.mem_of_head? h)).1

/-- **Ranking changes the order and nothing else.** -/
theorem mem_arrange {f : Facts ι} {k : Option (Nat × Nat)} {may : Node ι → Bool} {s : State ι} {a : Ask}
    {q : Spec ι} {n : Nat} :
    n ∈ arrange f k may s a q ↔ ∃ nd ∈ (able f k s.nodes a q).filter may, nd.id = n := by
  have hperm := List.mergeSort_perm ((able f k s.nodes a q).filter may) (nicer f s q)
  constructor
  · intro h
    obtain ⟨nd, hnd, e⟩ := List.mem_map.mp h
    refine ⟨nd, hperm.subset ?_, e⟩
    rcases List.mem_append.mp hnd with h | h
    · exact favourite_mem (Option.mem_toList.mp h)
    · exact h
  · rintro ⟨nd, hnd, e⟩
    exact List.mem_map.mpr ⟨nd, List.mem_append_right _ (hperm.symm.subset hnd), e⟩

/-! ## The plan

Where a job goes decides when the last one ends, and the order on each machine decides how long the
average one waits. So machines are chosen longest job first, and jobs then start shortest first. -/

/-- How much longer a placed job should take: the usual time of the past runs that took longer than it
has so far. One that has outlasted them all may take as long again. -/
def left (now : Nat) (g : Going) : Nat :=
  let ran := now - g.placed
  let longer := g.runs.filter (ran < ·)
  if longer.isEmpty then ran else median longer - ran

/-- When a machine should have room for the job, or `none` if work whose length nobody knows is in the way. -/
def opens (f : Facts ι) (s : State ι) (q : Spec ι) (nd : Node ι) : Option Nat :=
  let ends := f.going.filter (!·.runs.isEmpty) |>.map fun g => (g.job, left f.now g)
  (0 :: (ends.map (·.2)).mergeSort (fun x y => decide (x ≤ y))).find? fun t =>
    let still := s.alloc.filter fun al => !ends.any fun (j, e) => j == al.spec.id && decide (e ≤ t)
    decide (Res.le (Res.add (need q) (load still nd.id)) nd.cap)

/-- `time` on part of a machine, as time on all of it: the largest part it takes of any one kind counts. -/
def spread (f : Facts ι) (nd : Node ι) (part : Res ι) (time : Nat) : Nat :=
  let of (i : ι) := (part i * time + nd.cap i - 1) / nd.cap i
  max (of f.cores) (max (of f.gpu) (of f.ram))

/-- How long a machine needs for what is placed on it. -/
def backlog (f : Facts ι) (s : State ι) (nd : Node ι) : Nat :=
  (f.going.map fun g => ((s.alloc.find? (·.spec.id == g.job)).elim 0 fun al =>
    spread f nd (partLoad al.parts nd.id) (left f.now g))).sum

/-- A job, the machine planned for it, and how soon it should finish there. -/
structure Goal where
  job : Nat
  node : Nat
  done : Nat

/-- The machine that should finish the job first, where `later` says how soon each is done with what it
already has, and how much longer the job keeps it. A job with a machine to try out gets none, nor does an
overdue one, which takes whatever is free. -/
def goal (f : Facts ι) (kept : Option (Nat × Nat)) (s : State ι) (later : List (Nat × Nat)) (a : Ask) :
    Option (Goal × Nat) := do
  guard !overdue f a
  let q ← specOf s a
  let nodes := ranked f s q (able f kept s.nodes a q)
  guard (nodes.all (!untried a ·))
  let done (nd : Node ι) :=
    max ((later.lookup nd.id).getD 0) ((opens f s q nd).getD 0) + median (past a nd)
  let nd ← (nodes.filter fun nd => !(past a nd).isEmpty && (opens f s q nd).isSome).minOn? done
  return (⟨a.job, nd.id, done nd⟩, spread f nd (need q) (median (past a nd)))

def aim (f : Facts ι) (kept : Option (Nat × Nat)) (s : State ι) :
    List Ask → List (Nat × Nat) → List Goal
  | [], _ => []
  | a :: rest, later =>
    match goal f kept s later a with
    | none => aim f kept s rest later
    | some (g, more) =>
      g :: aim f kept s rest (later.map fun (n, t) => (n, if n = g.node then t + more else t))

def plan (f : Facts ι) (kept : Option (Nat × Nat)) (s : State ι) : List Goal :=
  aim f kept s (f.asks.mergeSort fun x y => decide (usual y ≤ usual x))
    (s.nodes.map fun nd => (nd.id, backlog f s nd))

def goalOf (goals : List Goal) (a : Ask) : Option Goal := goals.find? (·.job == a.job)

def planned (goals : List Goal) (a : Ask) (nd : Node ι) : Bool :=
  (goalOf goals a).all (·.node == nd.id)

/-- Running it on this machine now should end later than the plan does. -/
def slower (goals : List Goal) (a : Ask) (nd : Node ι) : Bool :=
  (goalOf goals a).any fun g => g.node != nd.id && decide (g.done < median (past a nd))

/-! ## Filling -/

def serve (L : Nat) (f : Facts ι) (kept : Option (Nat × Nat)) (may : Ask → Node ι → Bool)
    (s : State ι) (a : Ask) : State ι :=
  match specOf s a with
  | none => s
  | some q => tryJob L a.job (arrange f kept (may a) s a q) s

def serveAll (L : Nat) (f : Facts ι) (kept : Option (Nat × Nat)) (may : Ask → Node ι → Bool) :
    List Ask → State ι → State ι
  | [], s => s
  | a :: rest, s => serveAll L f kept may rest (serve L f kept may s a)

def giveUp (s : State ι) (asks : List Ask) : State ι := asks.foldl (fun s a => doCancel s a.job) s

def trying (f : Facts ι) : Facts ι := { f with asks := f.asks.filter (!gaveUp f ·) }

def onlyTried (f : Facts ι) (s : State ι) : State ι := giveUp s (f.asks.filter (gaveUp f))

/-- The machine kept clear while filling, and for which job. -/
def kept (f : Facts ι) (s : State ι) : Option (Nat × Nat) := promise (trying f) (onlyTried f s)

/-- Closes the jobs that were tried too often and places the others: first where the plan says, then on
what is left, unless that is slower. Also returns the plan. -/
def fill (L : Nat) (f : Facts ι) (s : State ι) : State ι × List Goal :=
  let (f, k, s) := (trying f, kept f s, onlyTried f s)
  let goals := plan f k s
  let asks := (inTurn f).map (·.2)
  (serveAll L f k (fun a nd => !slower goals a nd) asks (serveAll L f k (planned goals) asks s), goals)

/-- Why a job is still waiting. -/
inductive Why
  | tooBig            -- no machine here could run it even when empty
  | pausing
  | next (node : Nat) -- kept clear for it
  | behind (node : Nat)
  | room
  deriving DecidableEq, Repr

def why (f : Facts ι) (s : State ι) (goals : List Goal) (a : Ask) (q : Spec ι) : Why :=
  let held := s.nodes.any fun nd => suits f s.nodes a q nd && slower goals a nd &&
    decide (Res.le (Res.add (need q) (load s.alloc nd.id)) nd.cap)
  if !s.nodes.isEmpty && s.nodes.all fun nd => !couldRun a q nd then .tooBig
  else if pausing f a then .pausing
  else match (promise f s).filter (·.1 == a.job), (goalOf goals a).filter fun _ => held with
    | some (_, n), _ => .next n
    | none, some g => .behind g.node
    | none, none => .room

def reasons (f : Facts ι) (s : State ι) (goals : List Goal) : List (Nat × Why) :=
  f.asks.filterMap fun a => (specOf s a).map fun q => (a.job, why f s goals a q)

theorem serve_mono (L : Nat) (f : Facts ι) (k : Option (Nat × Nat)) (may : Ask → Node ι → Bool)
    (s : State ι) (a : Ask) :
    (serve L f k may s a).nodes = s.nodes ∧ (serve L f k may s a).queue.Sublist s.queue ∧
    s.alloc.Sublist (serve L f k may s a).alloc := by
  unfold serve; split
  · exact ⟨rfl, .refl _, .refl _⟩
  · exact tryJob_mono ..

theorem serveAll_mono (L : Nat) (f : Facts ι) (k : Option (Nat × Nat)) (may : Ask → Node ι → Bool) :
    ∀ (asks : List Ask) (s : State ι),
      (serveAll L f k may asks s).nodes = s.nodes ∧
      (serveAll L f k may asks s).queue.Sublist s.queue ∧
      s.alloc.Sublist (serveAll L f k may asks s).alloc
  | [], _ => ⟨rfl, .refl _, .refl _⟩
  | a :: rest, s => by
    have h1 := serve_mono L f k may s a
    have h2 := serveAll_mono L f k may rest (serve L f k may s a)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h1.2.2.trans h2.2.2⟩

theorem serve_inv {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L) (f : Facts ι)
    (k : Option (Nat × Nat)) (may : Ask → Node ι → Bool) (a : Ask) : Inv (serve L f k may s a) := by
  unfold serve; split
  · exact h
  · exact tryJob_inv L hL _ _ s h

theorem serveAll_inv (L : Nat) (hL : 0 < L) (f : Facts ι) (k : Option (Nat × Nat))
    (may : Ask → Node ι → Bool) : ∀ (asks : List Ask) (s : State ι), Inv s → Inv (serveAll L f k may asks s)
  | [], _, h => h
  | a :: rest, _, h => serveAll_inv L hL f k may rest _ (serve_inv h L hL f k may a)

omit [DecidableRel (@Res.le ι)] in
theorem giveUp_inv : ∀ (asks : List Ask) (s : State ι), Inv s → Inv (giveUp s asks)
  | [], _, h => h
  | a :: rest, _, h => giveUp_inv rest _ (doCancel_inv h a.job)

/-- Filling is safe whatever the caller reports. -/
theorem fill_inv {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L) (f : Facts ι) :
    Inv (fill L f s).1 := serveAll_inv L hL _ _ _ _ _ (serveAll_inv L hL _ _ _ _ _ (giveUp_inv _ s h))

omit [DecidableRel (@Res.le ι)] in
theorem giveUp_mono : ∀ (asks : List Ask) (s : State ι),
    (giveUp s asks).nodes = s.nodes ∧ (giveUp s asks).queue.Sublist s.queue
  | [], _ => ⟨rfl, .refl _⟩
  | a :: rest, s => by
    have h := giveUp_mono rest (doCancel s a.job)
    exact ⟨h.1, h.2.trans List.filter_sublist⟩

omit [DecidableRel (@Res.le ι)] in
theorem giveUp_ids (j : Nat) : ∀ (asks : List Ask) (s : State ι),
    j ∈ (giveUp s asks).ids ↔ j ∈ s.ids ∧ ∀ a ∈ asks, a.job ≠ j
  | [], _ => by simp [giveUp]
  | a :: rest, s => by
    have := (giveUp_ids j rest (doCancel s a.job)).trans (and_congr_left' (doCancel_ids s a.job j))
    simp only [List.forall_mem_cons]
    grind [giveUp]

theorem tryJob_ids (L j : Nat) : ∀ (ns : List Nat) (s : State ι), (tryJob L j ns s).ids.Perm s.ids
  | [], _ => .refl _
  | n :: ns, s => by
    simp only [tryJob]; split
    · exact tryJob_ids L j ns s
    · unfold placeOn; split
      · exact .refl _
      · exact doPlace_ids ..

theorem serveAll_ids (L : Nat) (f : Facts ι) (k : Option (Nat × Nat)) (may : Ask → Node ι → Bool) :
    ∀ (asks : List Ask) (s : State ι), (serveAll L f k may asks s).ids.Perm s.ids
  | [], _ => .refl _
  | a :: rest, s => by
    refine (serveAll_ids L f k may rest _).trans ?_
    unfold serve; split
    · exact .refl _
    · exact tryJob_ids ..

omit [DecidableRel (@Res.le ι)] in
theorem gaveUp_false {f : Facts ι} {a : Ask} : gaveUp f a = false ↔
    (a.failures.filter (!·.lost)).length < f.tooMany ∧ (a.failures.filter (·.lost)).length < f.mostLost := by
  have e : (not ∘ fun x : Failure => x.lost) = fun x => !x.lost := rfl
  simp only [gaveUp, List.partition_eq_filter_filter, decide_eq_false_iff_not, e]
  omega

/-- **Filling closes exactly the jobs that failed or were lost too often.** One under both limits is
never dropped, and one at either limit is never tried again. -/
theorem fill_closes (L : Nat) (f : Facts ι) (s : State ι) (j : Nat) :
    j ∈ (fill L f s).1.ids ↔ j ∈ s.ids ∧ ∀ a ∈ f.asks, a.job = j →
      (a.failures.filter (!·.lost)).length < f.tooMany ∧ (a.failures.filter (·.lost)).length < f.mostLost := by
  have h1 : j ∈ (fill L f s).1.ids ↔ j ∈ (onlyTried f s).ids :=
    ((serveAll_ids L _ _ _ _ _).trans (serveAll_ids L _ _ _ _ _)).mem_iff
  rw [h1, onlyTried, giveUp_ids]
  refine and_congr_right fun _ => ⟨fun h a ha e => ?_, fun h a ha e => ?_⟩
  · exact gaveUp_false.mp (by cases hg : gaveUp f a with
      | false => rfl
      | true => exact absurd e (h a (List.mem_filter.mpr ⟨ha, hg⟩)))
  · obtain ⟨ha, hg⟩ := List.mem_filter.mp ha
    simp [gaveUp_false.mpr (h a ha e)] at hg

theorem serveAll_blocked (L : Nat) (hL : 0 < L) (f : Facts ι) (k : Option (Nat × Nat))
    (may : Ask → Node ι → Bool) : ∀ (asks : List Ask) (s : State ι), Inv s → ∀ a ∈ asks,
      ∀ q ∈ (serveAll L f k may asks s).queue, q.id = a.job →
      ∀ nd ∈ able f k s.nodes a q, may a nd = true → ¬ Fits (serveAll L f k may asks s) q nd
  | [], _, _, _, ha, _, _, _, _, _, _ => by simp at ha
  | b :: rest, s, h, a, ha, q, hq, hqa, nd, hnd, hmay => by
    have h1 := serve_mono L f k may s b
    have h2 := serveAll_mono L f k may rest (serve L f k may s b)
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
      have hserve : serve L f k may s a = tryJob L a.job (arrange f k (may a) s a q) s := by
        unfold serve; rw [hspec]
      rw [hserve] at hq1
      have hup : nd.mode = Mode.up := by
        have := (List.mem_filter.mp hnd).2
        simp only [Bool.and_eq_true] at this
        have := suits_open this.1.1
        simp only [canTake, ready, Bool.and_eq_true] at this
        exact eq_of_beq this.1.1.1
      refine tryJob_blocked L a.job h _ q hq1 hqa nd (List.mem_filter.mp hnd).1
        (mem_arrange.mpr ⟨nd, List.mem_filter.mpr ⟨hnd, hmay⟩, rfl⟩) hup ?_
      rw [← hserve]
      exact hf.anti h2.2.2
    · exact serveAll_blocked L hL f k may rest _ (serve_inv h L hL f k may b) a ha q hq hqa nd
        (by rw [h1.1]; exact hnd) hmay

/-- **A machine is left idle only to finish sooner.** After filling, a job still waiting fits on none of
the machines it may use, except where it should end later than on the machine planned for it. -/
theorem fill_idle_only_to_finish_sooner {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L)
    (f : Facts ι) {a : Ask} (ha : a ∈ f.asks) {q : Spec ι} (hq : q ∈ (fill L f s).1.queue)
    (hqa : q.id = a.job) {nd : Node ι} (hnd : nd ∈ able f (kept f s) s.nodes a q) :
    ¬ Fits (fill L f s).1 q nd ∨ slower (fill L f s).2 a nd = true := by
  have hn : (onlyTried f s).nodes = s.nodes := (giveUp_mono _ s).1
  have hg : gaveUp f a = false := by
    cases hg : gaveUp f a with
    | false => rfl
    | true =>
      have hq := (serveAll_mono L _ _ _ _ _).2.1.subset ((serveAll_mono L _ _ _ _ _).2.1.subset hq)
      have := ((giveUp_ids q.id _ s).mp (List.mem_append_left _ (List.mem_map_of_mem hq))).2 a
        (List.mem_filter.mpr ⟨ha, hg⟩)
      exact absurd hqa.symm this
  have ht : a ∈ (inTurn (trying f)).map (·.2) :=
    (inTurn_perm (trying f)).symm.subset (List.mem_filter.mpr ⟨ha, by simp [hg]⟩)
  cases hs : slower (fill L f s).2 a nd with
  | true => exact .inr rfl
  | false =>
    refine .inl (serveAll_blocked L hL (trying f) (kept f s) _ _ _
      (serveAll_inv L hL _ _ _ _ _ (giveUp_inv _ s h)) a ht q hq hqa nd ?_ (by simp [← hs, fill]))
    rw [(serveAll_mono L _ _ _ _ _).1, show (giveUp s _).nodes = s.nodes from hn]; exact hnd

theorem guard_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  by_cases h : p <;> simp [guard, h]

theorem aim_none {f : Facts ι} {k : Option (Nat × Nat)} {s : State ι} {a : Ask} (ho : overdue f a = true) :
    ∀ (asks : List Ask) (later : List (Nat × Nat)), (∀ b ∈ asks, b.job = a.job → b = a) →
      goalOf (aim f k s asks later) a = none
  | [], _, _ => rfl
  | b :: rest, later, h => by
    have ih := fun l => aim_none (k := k) (s := s) ho rest l fun c hc => h c (List.mem_cons_of_mem _ hc)
    unfold aim
    split
    · exact ih _
    · rename_i g more hgoal
      simp only [goal, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some] at hgoal
      obtain ⟨_, hb, q, _, _, _, nd, _, he⟩ := hgoal
      have hj : g.job = b.job := by
        have := (Prod.mk.inj (Option.some.inj he)).1
        rw [← this]
      have : (g.job == a.job) = false := by
        rw [hj]
        refine beq_eq_false_iff_ne.mpr fun e => ?_
        rw [h b (by simp) e, ho] at hb
        simp at hb
      simp only [goalOf, List.find?_cons, this]
      exact ih _

/-- **Nothing usable is left idle for an overdue job,** so waiting to finish sooner has a limit. -/
theorem fill_leaves_nothing_idle_when_overdue {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L)
    (f : Facts ι) {a : Ask} (ha : a ∈ f.asks) (hu : ∀ b ∈ f.asks, b.job = a.job → b = a)
    (ho : a.submitted + f.patience ≤ f.now) {q : Spec ι}
    (hq : q ∈ (fill L f s).1.queue) (hqa : q.id = a.job) {nd : Node ι}
    (hnd : nd ∈ able f (kept f s) s.nodes a q) : ¬ Fits (fill L f s).1 q nd := by
  refine (fill_idle_only_to_finish_sooner h L hL f ha hq hqa hnd).resolve_right ?_
  have : goalOf (fill L f s).2 a = none :=
    aim_none (f := trying f) (decide_eq_true ho) _ _ fun b hb =>
      hu b (List.mem_filter.mp ((List.mergeSort_perm _ _).subset hb)).1
  simp [slower, this]

end Pool
