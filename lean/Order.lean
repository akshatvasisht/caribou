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
  margin : Nat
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

/-- Splits jobs, longest first, into those to start at once and the rest. A submitter's longest job starts
at once if it takes long enough next to all its others spread over the machines: started last, it would
finish long after them. `stopped` are the submitters whose longest job left was not. -/
def leaders (machines : Nat) : List Nat → List Ask → List Ask × List Ask
  | _, [] => ([], [])
  | stopped, a :: rest =>
    if !stopped.contains a.who && decide (0 < usual a) &&
        decide (3 * ((rest.filter (·.who == a.who)).map usual).sum ≤ usual a * machines) then
      let (first, others) := leaders machines stopped rest
      (a :: first, others)
    else
      let (first, others) := leaders machines (a.who :: stopped) rest
      (first, a :: others)

/-- After those, a submitter's jobs go shortest first, so that few wait for a long one. -/
def ownOrder (machines : Nat) (asks : List Ask) : List Ask :=
  let (first, others) := leaders machines [] (asks.mergeSort fun x y => decide (usual x ≤ usual y)).reverse
  first ++ others.reverse

/-- `asks` is oldest first, and equals stay in that order. -/
def inTurn (f : Facts ι) : List (Nat × Ask) :=
  (turns (f.going.map (·.who)) (ownOrder f.seen.length f.asks)).mergeSort before

theorem leaders_perm (machines : Nat) : ∀ (asks : List Ask) (stopped : List Nat),
    ((leaders machines stopped asks).1 ++ (leaders machines stopped asks).2).Perm asks
  | [], _ => .refl _
  | a :: rest, stopped => by
    unfold leaders; split
    · exact (leaders_perm machines rest stopped).cons a
    · exact List.perm_middle.trans ((leaders_perm machines rest _).cons a)

theorem ownOrder_perm (machines : Nat) (asks : List Ask) : (ownOrder machines asks).Perm asks :=
  ((List.reverse_perm _).append_left _).trans <| (leaders_perm machines _ []).trans <|
    (List.reverse_perm _).trans (List.mergeSort_perm _ _)

theorem turns_jobs : ∀ (asks : List Ask) (placed : List Nat), (turns placed asks).map (·.2) = asks
  | [], _ => rfl
  | a :: rest, placed => by simp [turns, turns_jobs rest]

/-- **Nobody is left out.** -/
theorem inTurn_perm (f : Facts ι) : ((inTurn f).map (·.2)).Perm f.asks := by
  refine ((List.mergeSort_perm _ before).map (·.2)).trans ?_
  rw [turns_jobs]
  exact ownOrder_perm _ _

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

/-- The machine to try first: the least busy one with room, unless past runs say another finishes
sooner by more than the margin. Of machines as busy as that one, one never tried comes first, or a
command that ran on one idle machine would never learn that another is faster. -/
def favourite (f : Facts ι) (s : State ι) (a : Ask) (q : Spec ι)
    (nodes : List (Node ι)) : Option (Node ι) :=
  let free := nodes.filter fun nd => decide (Res.le (Res.add (need q) (load s.alloc nd.id)) nd.cap)
  let untried (nd : Node ι) := a.runs.all (·.1 != nd.id)
  let timed := free.filter fun nd => !(past a nd).isEmpty
  (free.find? fun nd => untried nd && free.head?.any (nicer f s q nd ·)).or
    ((Plan.pick f.margin (fun nd => median (past a nd)) timed).or free.head?)

def arrange (f : Facts ι) (kept : Option (Nat × Nat)) (s : State ι) (a : Ask) (q : Spec ι) :
    List Nat :=
  let nodes := ranked f s q (able f kept s.nodes a q)
  ((favourite f s a q nodes).toList ++ nodes).map (·.id)

theorem favourite_mem {f : Facts ι} {s : State ι} {a : Ask} {q : Spec ι} {nodes : List (Node ι)}
    {nd : Node ι} (h : favourite f s a q nodes = some nd) : nd ∈ nodes := by
  simp only [favourite, Option.or_eq_some_iff] at h
  rcases h with h | ⟨_, h | ⟨_, h⟩⟩
  · exact (List.mem_filter.mp (List.mem_of_find?_eq_some h)).1
  · exact (List.mem_filter.mp (List.mem_filter.mp (Plan.pick_mem h)).1).1
  · exact (List.mem_filter.mp (List.mem_of_head? h)).1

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

/-! ## Whether to wait for a machine that is busy -/

/-- How much longer a placed job should take: the usual time of the past runs that took longer than it
has so far. One that has outlasted them all may take as long again. -/
def left (now : Nat) (g : Going) : Option Nat :=
  let ran := now - g.placed
  let longer := g.runs.filter (ran < ·)
  if g.runs.isEmpty then none
  else if longer.isEmpty then some ran
  else some (median longer - ran)

/-- The placed jobs that should still be there after `t`. -/
def still (f : Facts ι) (s : State ι) (t : Nat) : List (Alloc ι) :=
  s.alloc.filter fun al => !f.going.any fun g => g.job == al.spec.id && (left f.now g).any (· ≤ t)

/-- How soon a machine with no room for the job should have it. -/
def opens (f : Facts ι) (s : State ι) (q : Spec ι) (nd : Node ι) : Option Nat :=
  if Res.le (Res.add (need q) (load s.alloc nd.id)) nd.cap then none else
  ((f.going.filterMap (left f.now)).mergeSort (fun x y => decide (x ≤ y))).find? fun t =>
    decide (Res.le (Res.add (need q) (load (still f s t) nd.id)) nd.cap)

/-- A job left waiting for a machine, and how long it should run there. -/
structure Wait where
  job : Nat
  node : Nat
  run : Nat

/-- The machine to wait for: with no room now, but expected to finish the job sooner than the best one
with room by more than the margin. `ahead` are the jobs already waiting, counted one after another. -/
def waits (f : Facts ι) (kept : Option (Nat × Nat)) (ahead : List Wait) (s : State ι) (a : Ask) :
    Option Wait := do
  guard !overdue f a
  let q ← specOf s a
  let nodes := ranked f s q (able f kept s.nodes a q)
  let here ← favourite f s a q nodes
  guard !(past a here).isEmpty
  nodes.findSome? fun nd => do
    guard !(past a nd).isEmpty
    let room ← opens f s q nd
    let queued := ((ahead.filter (·.node == nd.id)).map (·.run)).sum
    let run := median (past a nd)
    guard ((room + queued + run) * (100 + f.margin) ≤ median (past a here) * 100)
    return ⟨a.job, nd.id, run⟩

theorem guard_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  by_cases h : p <;> simp [guard, h]

/-- **A job waits only where it should finish sooner,** by more than the margin, and never once it is
overdue. -/
theorem waits_sooner {f : Facts ι} {k : Option (Nat × Nat)} {ahead : List Wait} {s : State ι}
    {a : Ask} {w : Wait} (h : waits f k ahead s a = some w) :
    overdue f a = false ∧ ∃ q here nd room, specOf s a = some q ∧
      here ∈ able f k s.nodes a q ∧ past a here ≠ [] ∧
      nd ∈ able f k s.nodes a q ∧ nd.id = w.node ∧ past a nd ≠ [] ∧ opens f s q nd = some room ∧
      (room + median (past a nd)) * (100 + f.margin) ≤ median (past a here) * 100 := by
  simp only [waits, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some] at h
  obtain ⟨_, ho, q, hq, here, hh, _, hp, h⟩ := h
  obtain ⟨nd, hnd, h⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff, guard_some] at h
  obtain ⟨_, hr, room, hroom, _, hle, hw⟩ := h
  have hsub := (List.mergeSort_perm (able f k s.nodes a q) (nicer f s q)).subset
  refine ⟨by simpa using ho, q, here, nd, room, hq, hsub (favourite_mem hh), by simpa using hp,
    hsub hnd, ?_, by simpa using hr, hroom, Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hle⟩
  have := Option.some.inj hw
  rw [← this]

/-- **What it waits for is room that running jobs are expected to give back.** -/
theorem opens_room {f : Facts ι} {s : State ι} {q : Spec ι} {nd : Node ι} {t : Nat}
    (h : opens f s q nd = some t) : ¬ Fits s q nd ∧
      Res.le (Res.add (need q) (load (still f s t) nd.id)) nd.cap := by
  unfold opens at h
  split at h
  · exact absurd h (by simp)
  · rename_i hn
    exact ⟨hn, by simpa using List.find?_some h⟩

/-! ## Filling -/

def serve (L : Nat) (f : Facts ι) (kept : Option (Nat × Nat)) (s : State ι) (a : Ask) : State ι :=
  match specOf s a with
  | none => s
  | some q => tryJob L a.job (arrange f kept s a q) s

def serveAll (L : Nat) (f : Facts ι) (kept : Option (Nat × Nat)) :
    List Ask → List Wait → State ι → State ι × List Wait
  | [], ahead, s => (s, ahead)
  | a :: rest, ahead, s =>
    match waits f kept ahead s a with
    | some w => serveAll L f kept rest (w :: ahead) s
    | none => serveAll L f kept rest ahead (serve L f kept s a)

def giveUp (s : State ι) (asks : List Ask) : State ι := asks.foldl (fun s a => doCancel s a.job) s

def trying (f : Facts ι) : Facts ι := { f with asks := f.asks.filter (!gaveUp f ·) }

def onlyTried (f : Facts ι) (s : State ι) : State ι := giveUp s (f.asks.filter (gaveUp f))

/-- The machine kept clear while filling, and for which job. -/
def kept (f : Facts ι) (s : State ι) : Option (Nat × Nat) := promise (trying f) (onlyTried f s)

/-- Closes the jobs that were tried too often and places the others. Also says which are left waiting
for a machine that should finish them sooner. -/
def fill (L : Nat) (f : Facts ι) (s : State ι) : State ι × List Wait :=
  serveAll L (trying f) (kept f s) ((inTurn (trying f)).map (·.2)) [] (onlyTried f s)

/-- Why a job is still waiting. -/
inductive Why
  | tooBig            -- no machine here could run it even when empty
  | pausing
  | next (node : Nat) -- kept clear for it
  | behind (node : Nat)
  | room
  deriving DecidableEq, Repr

def why (f : Facts ι) (s : State ι) (waiting : List Wait) (a : Ask) (q : Spec ι) : Why :=
  if !s.nodes.isEmpty && s.nodes.all fun nd => !couldRun a q nd then .tooBig
  else if pausing f a then .pausing
  else match (promise f s).filter (·.1 == a.job), waiting.find? (·.job == a.job) with
    | some (_, n), _ => .next n
    | none, some w => .behind w.node
    | none, none => .room

def reasons (f : Facts ι) (s : State ι) (waiting : List Wait) : List (Nat × Why) :=
  f.asks.filterMap fun a => (specOf s a).map fun q => (a.job, why f s waiting a q)

theorem serve_mono (L : Nat) (f : Facts ι) (k : Option (Nat × Nat)) (s : State ι) (a : Ask) :
    (serve L f k s a).nodes = s.nodes ∧ (serve L f k s a).queue.Sublist s.queue ∧
    s.alloc.Sublist (serve L f k s a).alloc := by
  unfold serve; split
  · exact ⟨rfl, .refl _, .refl _⟩
  · exact tryJob_mono ..

theorem serveAll_mono (L : Nat) (f : Facts ι) (k : Option (Nat × Nat)) :
    ∀ (asks : List Ask) (ahead : List Wait) (s : State ι),
      (serveAll L f k asks ahead s).1.nodes = s.nodes ∧
      (serveAll L f k asks ahead s).1.queue.Sublist s.queue ∧
      s.alloc.Sublist (serveAll L f k asks ahead s).1.alloc
  | [], _, _ => ⟨rfl, .refl _, .refl _⟩
  | a :: rest, ahead, s => by
    unfold serveAll; split
    · exact serveAll_mono L f k rest _ s
    · have h1 := serve_mono L f k s a
      have h2 := serveAll_mono L f k rest ahead (serve L f k s a)
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h1.2.2.trans h2.2.2⟩

theorem serve_inv {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L) (f : Facts ι)
    (k : Option (Nat × Nat)) (a : Ask) : Inv (serve L f k s a) := by
  unfold serve; split
  · exact h
  · exact tryJob_inv L hL _ _ s h

theorem serveAll_inv (L : Nat) (hL : 0 < L) (f : Facts ι) (k : Option (Nat × Nat)) :
    ∀ (asks : List Ask) (ahead : List Wait) (s : State ι), Inv s →
      Inv (serveAll L f k asks ahead s).1
  | [], _, _, h => h
  | a :: rest, ahead, s, h => by
    unfold serveAll; split
    · exact serveAll_inv L hL f k rest _ s h
    · exact serveAll_inv L hL f k rest ahead _ (serve_inv h L hL f k a)

omit [DecidableRel (@Res.le ι)] in
theorem giveUp_inv : ∀ (asks : List Ask) (s : State ι), Inv s → Inv (giveUp s asks)
  | [], _, h => h
  | a :: rest, _, h => giveUp_inv rest _ (doCancel_inv h a.job)

/-- Filling is safe whatever the caller reports. -/
theorem fill_inv {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L) (f : Facts ι) :
    Inv (fill L f s).1 := serveAll_inv L hL _ _ _ _ _ (giveUp_inv _ s h)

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
  have h1 : j ∈ (fill L f s).1.ids ↔ j ∈ (onlyTried f s).ids := (serveAll_ids L _ _ _ _ _).mem_iff
  rw [h1, onlyTried, giveUp_ids]
  refine and_congr_right fun _ => ⟨fun h a ha e => ?_, fun h a ha e => ?_⟩
  · exact gaveUp_false.mp (by cases hg : gaveUp f a with
      | false => rfl
      | true => exact absurd e (h a (List.mem_filter.mpr ⟨ha, hg⟩)))
  · obtain ⟨ha, hg⟩ := List.mem_filter.mp ha
    simp [gaveUp_false.mpr (h a ha e)] at hg

/-- At some point while filling, the job was better off waiting. -/
def ChoseToWait (f : Facts ι) (k : Option (Nat × Nat)) (s : State ι) (a : Ask) : Prop :=
  ∃ ahead s' w, s'.nodes = s.nodes ∧ waits f k ahead s' a = some w

theorem serveAll_idle (L : Nat) (hL : 0 < L) (f : Facts ι) (k : Option (Nat × Nat)) :
    ∀ (asks : List Ask) (ahead : List Wait) (s : State ι), Inv s → ∀ a ∈ asks,
      ∀ q ∈ (serveAll L f k asks ahead s).1.queue, q.id = a.job →
      ∀ nd ∈ able f k s.nodes a q,
        ¬ Fits (serveAll L f k asks ahead s).1 q nd ∨ ChoseToWait f k s a
  | [], _, _, _, _, ha, _, _, _, _, _ => by simp at ha
  | b :: rest, ahead, s, h, a, ha, q, hq, hqa, nd, hnd => by
    unfold serveAll at hq ⊢
    split at hq
    · rename_i w hw
      rcases List.mem_cons.mp ha with rfl | ha
      · exact .inr ⟨ahead, s, w, rfl, hw⟩
      · exact serveAll_idle L hL f k rest _ s h a ha q hq hqa nd hnd
    · have h1 := serve_mono L f k s b
      have h2 := serveAll_mono L f k rest ahead (serve L f k s b)
      rcases List.mem_cons.mp ha with rfl | ha
      · refine .inl fun hf => ?_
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
          simp only [canTake, ready, Bool.and_eq_true] at this
          exact eq_of_beq this.1.1.1
        refine tryJob_blocked L a.job h _ q hq1 hqa nd (List.mem_filter.mp hnd).1
          (mem_arrange.mpr ⟨nd, hnd, rfl⟩) hup ?_
        rw [← hserve]
        exact hf.anti h2.2.2
      · have := serveAll_idle L hL f k rest ahead _ (serve_inv h L hL f k b) a ha q hq hqa nd
          (by rw [h1.1]; exact hnd)
        rcases this with h | ⟨x, s', w, hs, hw⟩
        · exact .inl h
        · exact .inr ⟨x, s', w, hs.trans h1.1, hw⟩

/-- **A machine is left idle only to finish sooner.** After filling, a job still waiting fits on none
of the machines it may use, or `waits_sooner` says why it was better off waiting. -/
theorem fill_idle_only_to_finish_sooner {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L)
    (f : Facts ι) {a : Ask} (ha : a ∈ f.asks) {q : Spec ι} (hq : q ∈ (fill L f s).1.queue)
    (hqa : q.id = a.job) {nd : Node ι} (hnd : nd ∈ able f (kept f s) s.nodes a q) :
    ¬ Fits (fill L f s).1 q nd ∨ ChoseToWait (trying f) (kept f s) s a := by
  have hn : (onlyTried f s).nodes = s.nodes := (giveUp_mono _ s).1
  have hg : gaveUp f a = false := by
    cases hg : gaveUp f a with
    | false => rfl
    | true =>
      have hq := (serveAll_mono L _ _ _ _ _).2.1.subset hq
      have := ((giveUp_ids q.id _ s).mp (List.mem_append_left _ (List.mem_map_of_mem hq))).2 a
        (List.mem_filter.mpr ⟨ha, hg⟩)
      exact absurd hqa.symm this
  have ht : a ∈ (inTurn (trying f)).map (·.2) :=
    (inTurn_perm (trying f)).symm.subset (List.mem_filter.mpr ⟨ha, by simp [hg]⟩)
  rcases serveAll_idle L hL (trying f) (kept f s) _ [] _ (giveUp_inv _ s h) a ht q hq hqa nd
    (by rw [show (giveUp s _).nodes = s.nodes from hn]; exact hnd) with h | ⟨x, s', w, hs, hw⟩
  · exact .inl h
  · exact .inr ⟨x, s', w, hs.trans hn, hw⟩

/-- **Nothing usable is left idle for an overdue job,** so waiting to finish sooner has a limit. -/
theorem fill_leaves_nothing_idle_when_overdue {s : State ι} (h : Inv s) (L : Nat) (hL : 0 < L)
    (f : Facts ι) {a : Ask} (ha : a ∈ f.asks) (ho : a.submitted + f.patience ≤ f.now) {q : Spec ι}
    (hq : q ∈ (fill L f s).1.queue) (hqa : q.id = a.job) {nd : Node ι}
    (hnd : nd ∈ able f (kept f s) s.nodes a q) : ¬ Fits (fill L f s).1 q nd :=
  (fill_idle_only_to_finish_sooner h L hL f ha hq hqa hnd).resolve_right
    fun ⟨_, _, _, _, hw⟩ => by
      have := (waits_sooner hw).1
      simp only [overdue, decide_eq_false_iff_not] at this
      exact this ho

end Pool
