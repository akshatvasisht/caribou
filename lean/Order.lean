import Kernel
import Std.Data.HashMap

/-!
# Who goes next, and where

The caller reports what it has seen. Everything it decides is here, so that no scheduling rule lives
outside the proofs. Jobs are placed one at a time against the state as it is by then, so jobs
arriving together spread out.
-/

set_option autoImplicit false

namespace Caribou
variable {ι : Type}

/-- One attempt that did not end by itself: it could not run or was killed, or its machine was lost. -/
structure Failure where
  node : Nat
  time : Nat
  lost : Bool

/-- What the caller knows about a waiting job. -/
structure Ask where
  job : Nat
  who : Nat
  submitted : Nat
  /-- The machines it may use, if not all. -/
  only : Option (List Nat)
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

/-- How long ago a machine was heard from, and what it last measured, if it has. A machine that the caller has
not heard from since it started is not listed. -/
structure Seen where
  node : Nat
  quiet : Nat
  busy : Nat
  /-- What programs outside the pool leave for its jobs. -/
  ram : Option Nat
  disk : Option Nat

structure Facts (ι : Type) where
  asks : List Ask
  going : List Going
  seen : List Seen
  /-- Machines that the owner wants to be empty. -/
  drained : List Nat
  /-- For each machine, how many different jobs in a row could not run there, and when the last was. -/
  trouble : List (Nat × Nat × Nat)
  cores : ι
  gpu : ι
  ram : ι
  now : Nat
  /-- Loads and speeds closer than this count as equal. -/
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

/-- So that a long queue is not searched once for each job. -/
def index {α : Type} (key : α → Nat) (l : List α) : Std.HashMap Nat α :=
  l.foldr (fun x m => m.insert (key x) x) ∅

theorem index_get {α : Type} (key : α → Nat) (l : List α) (k : Nat) :
    (index key l)[k]? = l.find? (key · == k) := by
  induction l with
  | nil => simp [index]
  | cons x t ih => simp only [index, List.foldr_cons, List.find?_cons] at ih ⊢; grind

abbrev Counts := Std.HashMap Nat Nat
def Counts.add (m : Counts) (who : Nat) : Counts := m.insert who (m.getD who 0 + 1)

/-- Number each job by how many of its submitter's jobs are placed or ahead of it. -/
def turns : Counts → List Ask → List (Nat × Ask)
  | _, [] => []
  | placed, a :: rest => (placed.getD a.who 0, a) :: turns (placed.add a.who) rest

/-- Times are sorted, so this is the median. -/
def median (times : List Nat) : Nat := times.getD (times.length / 2) 0

/-- How long a job usually takes where it is fastest. One with no past runs counts as short, so that its
time becomes known. -/
def usual (a : Ask) : Nat :=
  (((a.runs.map (·.2)).filter (!·.isEmpty)).map median).min?.getD 0

/-- It has waited longer for its length. So quick jobs go first, and no stream of them holds up a long one
for ever. -/
def moreDue (f : Facts ι) (x y : Ask) : Bool :=
  decide ((f.now - y.submitted) * max 1 (usual x) ≤ (f.now - x.submitted) * max 1 (usual y))

/-- `asks` is oldest first, and equals stay in that order. -/
def inTurn (f : Facts ι) : List (Nat × Ask) :=
  (turns (f.going.foldl (·.add ·.who) ∅) (f.asks.mergeSort (moreDue f))).mergeSort fun x y => decide (x.1 ≤ y.1)

theorem turns_jobs : ∀ (asks : List Ask) (placed : Counts), (turns placed asks).map (·.2) = asks
  | [], _ => rfl
  | a :: rest, placed => by simp [turns, turns_jobs rest]

/-- **Nobody is left out.** -/
theorem inTurn_perm (f : Facts ι) : ((inTurn f).map (·.2)).Perm f.asks := by
  refine ((List.mergeSort_perm (turns _ _) _).map (·.2)).trans ?_
  rw [turns_jobs]
  exact List.mergeSort_perm _ _

/-- **Turns are kept.** Nobody's next job goes ahead of someone who has had fewer turns. -/
theorem inTurn_sorted (f : Facts ι) : (inTurn f).Pairwise fun x y => x.1 ≤ y.1 := by
  exact (List.pairwise_mergeSort (by grind) (by grind) _).imp of_decide_eq_true

/-! ## What to book -/

/-- What is known about a new job: what its submitter gave, the least to book where nothing was given, and
what past runs used. -/
structure Wish (ι : Type) where
  given : ι → Option Nat
  least : Res ι
  learned : Res ι
  each : Res ι
  only : Option (List Nat)

/-- What was learned counts only as far as a machine has it. -/
def Wish.upTo (w : Wish ι) (cap : Res ι) : Res ι := fun i =>
  (w.given i).getD (Nat.max (w.least i) (Nat.min (w.learned i) (cap i)))

def mayUse (only : Option (List Nat)) (nd : Node ι) : Bool := only.all (·.contains nd.id)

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

/-- Machines that are switched off still count. If there are none yet, one may still join. -/
def refused [DecidableRel (@Res.le ι)] (w : Wish ι) (named : Option Nat) (nodes : List (Node ι)) : Bool :=
  let could := nodes.filter fun nd => mayUse (named.map ([·])) nd
  !could.isEmpty && !could.any fun nd => decide (Res.le (Res.max (w.upTo Res.zero) w.each) nd.cap)

/-- **Only a job that could never run is refused.** -/
theorem refused_fits_nowhere [DecidableRel (@Res.le ι)] {ram cores : ι} {w : Wish ι} {named : Option Nat}
    {nodes : List (Node ι)} {nd : Node ι} (h : refused w named nodes = true) (hn : nd ∈ nodes)
    (hu : mayUse (named.map ([·])) nd = true) :
    ¬ Res.le (Res.max (book ram cores w nodes) w.each) nd.cap := by
  intro hfits
  have hno : ¬ Res.le (Res.max (w.upTo Res.zero) w.each) nd.cap := by
    simp only [refused, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.mem_filter, decide_eq_true_eq] at h
    exact h.2 nd ⟨hn, hu⟩
  refine hno fun i => Nat.le_trans ?_ (hfits i)
  cases hg : w.given i with
  | some n => simp [Res.max, Wish.upTo, book, hg]
  | none =>
    have := book_least (ram := ram) (cores := cores) (nodes := nodes) hg
    simp only [Res.max, Wish.upTo, hg, Option.getD_none, Res.zero, Nat.min_zero, Nat.max_zero]
    exact Nat.max_le.mpr ⟨Nat.le_trans this (Nat.le_max_left _ _), Nat.le_max_right _ _⟩

/-! ## Which machines a job may use -/

variable [DecidableRel (@Res.le ι)]

/-- Big enough when empty, and one of those the job may use. -/
def couldRun (a : Ask) (q : Spec ι) (nd : Node ι) : Bool :=
  decide (Res.le (need q) nd.cap) && mayUse a.only nd

def wastesGpu (f : Facts ι) (q : Spec ι) (nd : Node ι) : Bool :=
  decide (0 < nd.cap f.gpu) && q.demand f.gpu == 0

abbrev Specs (ι : Type) := Std.HashMap Nat (Spec ι)
def specsOf (s : State ι) : Specs ι := index (·.id) s.queue
def specOf (specs : Specs ι) (a : Ask) : Option (Spec ι) := specs[a.job]?

def answers (f : Facts ι) (nd : Node ι) : Bool :=
  f.seen.any fun m => m.node == nd.id && decide (m.quiet ≤ f.silence)

/-- Programs outside the pool leave room for this job, if no other runs there. -/
def hasMemory (f : Facts ι) (q : Spec ι) (nd : Node ι) : Bool :=
  f.seen.all fun m => m.node != nd.id || m.ram.all (decide <| q.demand f.ram ≤ ·)
def hasDisk (f : Facts ι) (nd : Node ι) : Bool :=
  f.seen.all fun m => m.node != nd.id || m.disk.all (decide <| f.leastDisk ≤ ·)

/-- Why a machine takes no new work, however little is booked on it. -/
inductive Shut
  | drained | owner | silent | memory | disk
  deriving DecidableEq, Repr

def shut (f : Facts ι) (q : Spec ι) (nd : Node ι) : Option Shut :=
  if f.drained.contains nd.id then some .drained
  else if nd.mode != .up then some .owner
  else if !answers f nd then some .silent
  else if !hasDisk f nd then some .disk
  else if !hasMemory f q nd then some .memory
  else none

def overdue (f : Facts ι) (a : Ask) : Bool := decide (a.submitted + f.patience ≤ f.now)

/-! ### After a failure -/

/-- The wait doubles with each failure, up to 64 times the first. -/
def wait (pause : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pause * 2 ^ min n 6

/-- One loss counts against neither the job nor the machine. If the job brought it down, it does so once more. -/
def counted (l : List Failure) : List Failure := l.eraseP (·.lost)

def pausing (f : Facts ι) (a : Ask) : Bool :=
  let last := (a.failures.map (·.time)).foldl max 0
  decide (f.now < last + wait f.pause (counted a.failures).length)

/-- It failed too often, or it was on too many machines when they were lost. -/
def gaveUp (f : Facts ι) (a : Ask) : Bool :=
  let (lost, failed) := a.failures.partition (·.lost)
  decide (f.tooMany ≤ failed.length ∨ f.mostLost ≤ lost.length)

def resting (f : Facts ι) (n : Nat) : Bool :=
  f.trouble.any fun (m, jobs, last) => m == n && decide (f.tooMany ≤ jobs ∧ f.now < last + f.rest)

def doubtful (f : Facts ι) (a : Ask) (nd : Node ι) : Bool :=
  !(counted (a.failures.filter (·.node == nd.id))).isEmpty || a.erred.contains nd.id || resting f nd.id

def canTake (f : Facts ι) (a : Ask) (q : Spec ι) (nd : Node ι) : Bool :=
  couldRun a q nd && (shut f q nd).isNone

def prefer (p : Node ι → Bool) (nodes : List (Node ι)) : List (Node ι) :=
  if nodes.any p then nodes.filter p else nodes

/-- The machines that can take the job now, and doubtful ones only if all of those are. -/
def suited (f : Facts ι) (nodes : List (Node ι)) (a : Ask) (q : Spec ι) : List (Node ι) :=
  prefer (!doubtful f a ·) (nodes.filter (canTake f a q))

theorem mem_suited {f : Facts ι} {nodes : List (Node ι)} {a : Ask} {q : Spec ι} {nd : Node ι} :
    nd ∈ suited f nodes a q ↔ (nd ∈ nodes ∧ canTake f a q nd = true) ∧
      (doubtful f a nd = true → ∀ m ∈ nodes, canTake f a q m = true → doubtful f a m = true) := by
  unfold suited prefer; split <;> grind

/-- **No job waits for ever because of its failures.** -/
theorem wait_le (pause n : Nat) : wait pause n ≤ pause * 64 := by
  cases n with
  | zero => simp [wait]
  | succ n =>
    have : 2 ^ min n 6 ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right n 6)
    exact Nat.mul_le_mul_left _ this

/-- `kept` is the promise. -/
def able (f : Facts ι) (kept : Option (Nat × Nat)) (nodes : List (Node ι)) (a : Ask) (q : Spec ι) :
    List (Node ι) :=
  (suited f nodes a q).filter fun nd => !pausing f a && kept.all fun (j, m) => m != nd.id || j == a.job

/-- **A promised machine takes no other work,** so an overdue job cannot be starved. -/
theorem promised_is_kept {f : Facts ι} {j m : Nat} {nodes : List (Node ι)} {a : Ask} {q : Spec ι}
    {nd : Node ι} (h : nd ∈ able f (some (j, m)) nodes a q) (hm : nd.id = m) : a.job = j := by
  grind [able]

theorem mem_able {f : Facts ι} {k : Option (Nat × Nat)} {nodes : List (Node ι)} {a : Ask} {q : Spec ι}
    {nd : Node ι} (h : nd ∈ able f k nodes a q) : nd ∈ nodes ∧ canTake f a q nd = true :=
  (mem_suited.mp (List.mem_filter.mp h).1).1

/-- **A job goes only where it was allowed to,** to a machine that still answers and is not drained, and never where
outside work has left too little memory or disk. -/
theorem able_allowed {f : Facts ι} {k : Option (Nat × Nat)} {nodes : List (Node ι)} {a : Ask}
    {q : Spec ι} {nd : Node ι} (h : nd ∈ able f k nodes a q) :
    (∀ ns, a.only = some ns → nd.id ∈ ns) ∧ nd.id ∉ f.drained ∧ (∃ m ∈ f.seen, m.node = nd.id ∧ m.quiet ≤ f.silence) ∧
    ∀ m ∈ f.seen, m.node = nd.id →
      (∀ ram, m.ram = some ram → q.demand f.ram ≤ ram) ∧ ∀ disk, m.disk = some disk → f.leastDisk ≤ disk := by
  grind [mem_able h, canTake, shut, answers, couldRun, mayUse, hasMemory, hasDisk]

/-- **A doubtful machine is the last resort:** it is used only if every machine open to the job is. -/
theorem doubt_is_kept {f : Facts ι} {k : Option (Nat × Nat)} {nodes : List (Node ι)} {a : Ask}
    {q : Spec ι} {nd : Node ι} (h : nd ∈ able f k nodes a q) (hd : doubtful f a nd = true) :
    ∀ m ∈ nodes, canTake f a q m = true → doubtful f a m = true := by grind [able, mem_suited]

/-- **Doubt never strands a job.** If any machine is open to it, some machine will have it. -/
theorem never_stranded {f : Facts ι} {nodes : List (Node ι)} {a : Ask} {q : Spec ι} {nd : Node ι}
    (hm : nd ∈ nodes) (ho : canTake f a q nd = true) (hp : pausing f a = false) :
    able f none nodes a q ≠ [] := by
  simp only [able, ne_eq, List.filter_eq_nil_iff, mem_suited]; grind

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

/-- The command never ran there. -/
def untried (a : Ask) (nd : Node ι) : Bool := a.runs.all (·.1 != nd.id)

/-- How long the command should take there. Where it never ran, as long as its best run elsewhere, by how fast the
machines are. The best, so that an idle machine gets its chance. Nothing is guessed for a machine with a GPU if the job
needs none, so that it still comes last. -/
def expected (f : Facts ι) (s : State ι) (a : Ask) (q : Spec ι) (nd : Node ι) : Option Nat :=
  if !(past a nd).isEmpty then some (median (past a nd))
  else if !untried a nd || wastesGpu f q nd then none
  else
    let work := a.runs.flatMap fun (n, times) => (s.nodes.filter (·.id == n)).flatMap fun m => times.map (· * m.speed)
    work.min?.map (· / max 1 nd.speed)

/-- The machine to use of those with room: the one where the command should take least. If it never ran, the least
busy of the fastest. -/
def favourite (f : Facts ι) (s : State ι) (a : Ask) (q : Spec ι) (room : List (Node ι)) : Option (Node ι) :=
  let free := ranked f s q room
  let timed := free.filter fun nd => (expected f s a q nd).isSome
  let new := prefer (!wastesGpu f q ·) free
  (timed.minOn? fun nd => (expected f s a q nd).getD 0).or
    ((new.find? fun nd => new.all fun other => decide (other.speed * (100 - f.step) ≤ nd.speed * 100)).or free.head?)

omit [DecidableRel (@Res.le ι)] in
theorem favourite_mem {f : Facts ι} {s : State ι} {a : Ask} {q : Spec ι} {room : List (Node ι)}
    {nd : Node ι} (h : favourite f s a q room = some nd) : nd ∈ room := by
  simp only [favourite, Option.or_eq_some_iff] at h
  refine (List.mergeSort_perm _ _).subset (?_ : nd ∈ ranked f s q room)
  rcases h with h | ⟨_, h | ⟨_, h⟩⟩
  · exact (List.mem_filter.mp (List.minOn?_mem h)).1
  · have := List.mem_of_find?_eq_some h
    grind [prefer]
  · exact List.mem_of_head? h

omit [DecidableRel (@Res.le ι)] in
/-- **Ranking leaves no machine idle.** -/
theorem favourite_none {f : Facts ι} {s : State ι} {a : Ask} {q : Spec ι} {room : List (Node ι)}
    (h : favourite f s a q room = none) : room = [] := by
  simp only [favourite, Option.or_eq_none_iff, List.head?_eq_none_iff] at h
  exact List.perm_nil.mp (h.2.2 ▸ (List.mergeSort_perm _ _).symm)

/-- What is booked there still fits beside the programs outside the pool. It counts what is booked, not
what is in use, since a job that has just started uses little yet. -/
def sparedBy (f : Facts ι) (booked : Res ι) (q : Spec ι) (nd : Node ι) : Bool :=
  f.seen.all fun m => m.node != nd.id || m.ram.all (decide <| q.demand f.ram + booked f.ram ≤ ·)

def spared (f : Facts ι) (s : State ι) (q : Spec ι) (nd : Node ι) : Bool := sparedBy f (load s.alloc nd.id) q nd

omit [DecidableRel (@Res.le ι)] in
theorem spared_anti {f : Facts ι} {s s' : State ι} {q : Spec ι} {nd : Node ι}
    (ha : s.alloc.Sublist s'.alloc) (h : spared f s' q nd = true) : spared f s q nd = true := by
  have := load_sublist nd.id ha f.ram
  simp only [spared, sparedBy, List.all_eq_true, Bool.or_eq_true, Option.all_eq_true, decide_eq_true_eq] at h ⊢
  exact fun m hm => (h m hm).imp_right fun h r hr => Nat.le_trans (Nat.add_le_add_left this _) (h r hr)

def fitsBeside (f : Facts ι) (booked : Res ι) (q : Spec ι) (nd : Node ι) : Bool :=
  decide (Res.le (Res.add (need q) booked) nd.cap) && sparedBy f booked q nd

def fitsNow (f : Facts ι) (s : State ι) (q : Spec ι) (nd : Node ι) : Bool := fitsBeside f (load s.alloc nd.id) q nd

theorem fitsNow_iff {f : Facts ι} {s : State ι} {q : Spec ι} {nd : Node ι} :
    fitsNow f s q nd = true ↔ Fits s q nd ∧ spared f s q nd = true := by
  simp [fitsNow, fitsBeside, spared, Fits]

theorem fitsNow_anti {f : Facts ι} {s s' : State ι} {q : Spec ι} {nd : Node ι}
    (ha : s.alloc.Sublist s'.alloc) (h : fitsNow f s' q nd = true) : fitsNow f s q nd = true := by
  rw [fitsNow_iff] at h ⊢
  exact ⟨h.1.anti ha, spared_anti ha h.2⟩

/-- The machines with room for the job, of those `may` allows. -/
def withRoom (f : Facts ι) (kept : Option (Nat × Nat)) (may : Node ι → Bool) (s : State ι) (a : Ask)
    (q : Spec ι) : List (Node ι) :=
  (able f kept s.nodes a q).filter fun nd => fitsNow f s q nd && may nd

/-! ## The plan

Where a job goes decides when the last one ends, and the order on each machine decides how long the
average one waits. So machines are chosen longest job first, and jobs then start shortest first. -/

/-- How much longer a placed job should take: the usual time of the past runs that took longer than it
has so far. One that has outlasted them all may take as long again. -/
def left (now : Nat) (g : Going) : Nat :=
  let ran := now - g.placed
  let longer := g.runs.filter (ran < ·)
  if longer.isEmpty then ran else median longer - ran

section
variable {κ : Nat}

/-- What is still booked on a machine at each time one of its jobs should end, soonest first. Work whose length
nobody knows never ends. -/
def endings (f : Facts (Fin κ)) (s : State (Fin κ)) (nd : Node (Fin κ)) : List (Nat × Vector Nat κ) :=
  let here := s.alloc.filter (onNode nd.id)
  let ends := f.going.filter (fun g => !g.runs.isEmpty && here.any (·.spec.id == g.job)) |>.map fun g =>
    (g.job, left f.now g)
  (0 :: ends.map (·.2)).mergeSort (fun x y => decide (x ≤ y)) |>.map fun t =>
    (t, .ofFn (load (here.filter fun al => !ends.any fun (j, e) => j == al.spec.id && decide (e ≤ t)) nd.id))

/-- When a machine should have room for the job, or `none` if work whose length nobody knows is in the way. -/
def opens (f : Facts (Fin κ)) (q : Spec (Fin κ)) (nd : Node (Fin κ)) (endings : List (Nat × Vector Nat κ)) :
    Option Nat :=
  (endings.find? fun e => fitsBeside f (e.2[·]) q nd).map (·.1)

end

/-- `time` on part of a machine, as time on all of it: the largest part it takes of any one kind counts. -/
def spread (f : Facts ι) (nd : Node ι) (part : Res ι) (time : Nat) : Nat :=
  let of (i : ι) := (part i * time + nd.cap i - 1) / nd.cap i
  max (of f.cores) (max (of f.gpu) (of f.ram))

/-- How long a machine needs for what is placed on it. -/
def backlog (f : Facts ι) (s : State ι) (nd : Node ι) : Nat :=
  (f.going.map fun g => ((s.alloc.find? (·.spec.id == g.job)).elim 0 fun al =>
    spread f nd (sum (· == nd.id) al.parts) (left f.now g))).sum

/-- The oldest overdue job that some machine can run, and the machine kept clear for it: the one with the least work
left. Nothing is kept clear where programs outside the pool leave too little room, as that would only stop the
others. It is chosen anew each time, or a job there that hangs could hold up the overdue one for ever. -/
def promise (f : Facts ι) (s : State ι) : Option (Nat × Nat) :=
  let specs := specsOf s
  f.asks.findSome? fun a => do
    guard (overdue f a && !pausing f a)
    let q ← specOf specs a
    let nd ← (prefer (!wastesGpu f q ·) (suited f s.nodes a q)).minOn? (backlog f s)
    return (a.job, nd.id)

/-- A job, the machine planned for it, and how soon it should finish there. -/
structure Goal where
  job : Nat
  node : Nat
  done : Nat

/-- A machine as the plan sees it: when it is done with what it already has, and its `endings`. -/
structure Outlook (κ : Nat) where
  node : Nat
  done : Nat
  endings : List (Nat × Vector Nat κ)

/-- The machine that should finish the job first, and how much longer the job keeps it. Of several, one with a GPU comes
last for a job that needs none, and then the first in `s` is taken. A command that has yet to run on some machine gets
none, since a guess is no ground to wait. Nor does an overdue job, which takes whatever is free. -/
def goal {κ : Nat} (specs : Specs (Fin κ)) (f : Facts (Fin κ)) (kept : Option (Nat × Nat)) (s : State (Fin κ))
    (ahead : List (Outlook κ)) (a : Ask) : Option (Goal × Nat) := do
  guard !overdue f a
  let q ← specOf specs a
  let nodes := able f kept s.nodes a q
  guard (nodes.all fun nd => !untried a nd || wastesGpu f q nd)
  let ends := nodes.filterMap fun nd => do
    let o ← ahead.find? (·.node == nd.id)
    let free ← opens f q nd o.endings
    guard !(past a nd).isEmpty
    return (nd, max o.done free + median (past a nd))
  let (nd, done) ← ends.minOn? fun (nd, done) => 2 * done + (wastesGpu f q nd).toNat
  return (⟨a.job, nd.id, done⟩, spread f nd (need q) (median (past a nd)))

def aim {κ : Nat} (specs : Specs (Fin κ)) (f : Facts (Fin κ)) (kept : Option (Nat × Nat)) (s : State (Fin κ)) :
    List Ask → List (Outlook κ) → List Goal
  | [], _ => []
  | a :: rest, ahead =>
    match goal specs f kept s ahead a with
    | none => aim specs f kept s rest ahead
    | some (g, more) =>
      g :: aim specs f kept s rest (ahead.map fun o => { o with done := if o.node = g.node then o.done + more else o.done })

def plan {κ : Nat} (f : Facts (Fin κ)) (kept : Option (Nat × Nat)) (s : State (Fin κ)) : List Goal :=
  let s := { s with nodes := s.nodes.mergeSort fun x y => decide (level f s x ≤ level f s y) }
  aim (specsOf s) f kept s (f.asks.mergeSort fun x y => decide (usual y ≤ usual x))
    (s.nodes.map fun nd => ⟨nd.id, backlog f s nd, endings f s nd⟩)

abbrev Goals := Std.HashMap Nat Goal
def goalOf (goals : Goals) (a : Ask) : Option Goal := goals[a.job]?

def planned (goals : Goals) (a : Ask) (nd : Node ι) : Bool :=
  (goalOf goals a).all (·.node == nd.id)

/-- Running it on this machine now should end later than the plan does. -/
def slower (goals : Goals) (a : Ask) (nd : Node ι) : Bool :=
  (goalOf goals a).any fun g => g.node != nd.id && decide (g.done < median (past a nd))

/-! ## Filling -/

def serve (specs : Specs ι) (L : Nat → Nat) (f : Facts ι) (kept : Option (Nat × Nat)) (may : Ask → Node ι → Bool)
    (s : State ι) (a : Ask) : State ι :=
  match specOf specs a with
  | none => s
  | some q => match favourite f s a q (withRoom f kept (may a) s a q) with
    | none => s
    | some nd => placeOn L s q nd.id

def serveAll (specs : Specs ι) (L : Nat → Nat) (f : Facts ι) (kept : Option (Nat × Nat)) (may : Ask → Node ι → Bool) :
    List Ask → State ι → State ι
  | [], s => s
  | a :: rest, s => serveAll specs L f kept may rest (serve specs L f kept may s a)

def giveUp (s : State ι) (asks : List Ask) : State ι := asks.foldl (fun s a => doCancel s a.job) s

def trying (f : Facts ι) : Facts ι := { f with asks := f.asks.filter (!gaveUp f ·) }

def onlyTried (f : Facts ι) (s : State ι) : State ι := giveUp s (f.asks.filter (gaveUp f))

/-- The machine kept clear while filling, and for which job. -/
def kept (f : Facts ι) (s : State ι) : Option (Nat × Nat) := promise (trying f) (onlyTried f s)

/-- Closes the jobs that were tried too often and places the others: first where the plan says, then on
what is left, unless that is slower. Also returns the plan. -/
def fill {κ : Nat} (L : Nat → Nat) (f : Facts (Fin κ)) (s : State (Fin κ)) : State (Fin κ) × Goals :=
  let (f, k, s) := (trying f, kept f s, onlyTried f s)
  let goals := index (·.job) (plan f k s)
  let specs := specsOf s
  let asks := (inTurn f).map (·.2)
  (serveAll specs L f k (fun a nd => !slower goals a nd) asks (serveAll specs L f k (planned goals) asks s), goals)

/-- Why a job is still waiting. -/
inductive Why
  | tooBig            -- no machine here could run it even when empty
  | pausing
  | next (node : Nat) -- kept clear for it
  | behind (node : Nat)
  | shut (nodes : List (Nat × Shut)) -- every machine that could run it
  | room
  deriving DecidableEq, Repr

def why (f : Facts ι) (s : State ι) (kept : Option (Nat × Nat)) (goals : Goals) (a : Ask) (q : Spec ι) : Why :=
  let held := (suited f s.nodes a q).any fun nd => fitsNow f s q nd && slower goals a nd
  let could := s.nodes.filter (couldRun a q)
  let closed := could.filterMap fun nd => (shut f q nd).map (nd.id, ·)
  if !s.nodes.isEmpty && could.isEmpty then .tooBig
  else if pausing f a then .pausing
  else match kept.filter (·.1 == a.job), (goalOf goals a).filter fun _ => held with
    | some (_, n), _ => .next n
    | none, some g => .behind g.node
    | none, none => if !could.isEmpty && closed.length = could.length then .shut closed else .room

def reasons (f : Facts ι) (s : State ι) (goals : Goals) : List (Nat × Why) :=
  let kept := promise f s
  let specs := specsOf s
  f.asks.filterMap fun a => (specOf specs a).map fun q => (a.job, why f s kept goals a q)

theorem serve_mono (specs : Specs ι) (L : Nat → Nat) (f : Facts ι) (k : Option (Nat × Nat)) (may : Ask → Node ι → Bool)
    (s : State ι) (a : Ask) :
    (serve specs L f k may s a).nodes = s.nodes ∧ (serve specs L f k may s a).queue.Sublist s.queue ∧
    s.alloc.Sublist (serve specs L f k may s a).alloc := by grind [serve, placeOn, doPlace_mono]

theorem serveAll_mono (specs : Specs ι) (L : Nat → Nat) (f : Facts ι) (k : Option (Nat × Nat)) (may : Ask → Node ι → Bool) :
    ∀ (asks : List Ask) (s : State ι),
      (serveAll specs L f k may asks s).nodes = s.nodes ∧
      (serveAll specs L f k may asks s).queue.Sublist s.queue ∧
      s.alloc.Sublist (serveAll specs L f k may asks s).alloc
  | [], _ => ⟨rfl, .refl _, .refl _⟩
  | a :: rest, s => by
    have h1 := serve_mono specs L f k may s a
    have h2 := serveAll_mono specs L f k may rest (serve specs L f k may s a)
    exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h1.2.2.trans h2.2.2⟩

theorem serve_inv (specs : Specs ι) {s : State ι} (h : Inv s) (L : Nat → Nat) (hL : ∀ t, 0 < L t) (f : Facts ι)
    (k : Option (Nat × Nat)) (may : Ask → Node ι → Bool) (a : Ask) : Inv (serve specs L f k may s a) := by
  grind [serve, placeOn, doPlace_inv]

theorem serveAll_inv (specs : Specs ι) (L : Nat → Nat) (hL : ∀ t, 0 < L t) (f : Facts ι) (k : Option (Nat × Nat))
    (may : Ask → Node ι → Bool) : ∀ (asks : List Ask) (s : State ι), Inv s → Inv (serveAll specs L f k may asks s)
  | [], _, h => h
  | a :: rest, _, h => serveAll_inv specs L hL f k may rest _ (serve_inv specs h L hL f k may a)

omit [DecidableRel (@Res.le ι)] in
theorem giveUp_inv : ∀ (asks : List Ask) (s : State ι), Inv s → Inv (giveUp s asks)
  | [], _, h => h
  | a :: rest, _, h => giveUp_inv rest _ (doCancel_inv h a.job)

/-- Filling is safe whatever the caller reports. -/
theorem fill_inv {κ : Nat} {s : State (Fin κ)} (h : Inv s) (L : Nat → Nat) (hL : ∀ t, 0 < L t) (f : Facts (Fin κ)) :
    Inv (fill L f s).1 := serveAll_inv _ L hL _ _ _ _ _ (serveAll_inv _ L hL _ _ _ _ _ (giveUp_inv _ s h))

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

theorem serveAll_ids (specs : Specs ι) (L : Nat → Nat) (f : Facts ι) (k : Option (Nat × Nat)) (may : Ask → Node ι → Bool)
    (asks : List Ask) (s : State ι) : (serveAll specs L f k may asks s).ids.Perm s.ids := by
  induction asks generalizing s with
  | nil => rfl
  | cons a rest ih => exact (ih _).trans (by grind [serve, placeOn, doPlace_ids])

omit [DecidableRel (@Res.le ι)] in
theorem gaveUp_false {f : Facts ι} {a : Ask} : gaveUp f a = false ↔
    (a.failures.filter (!·.lost)).length < f.tooMany ∧ (a.failures.filter (·.lost)).length < f.mostLost := by
  simp [gaveUp, List.partition_eq_filter_filter, Function.comp_def]

/-- **Filling closes exactly the jobs that failed or were lost too often.** One under both limits is
never dropped, and one at either limit is never tried again. -/
theorem fill_closes {κ : Nat} (L : Nat → Nat) (f : Facts (Fin κ)) (s : State (Fin κ)) (j : Nat) :
    j ∈ (fill L f s).1.ids ↔ j ∈ s.ids ∧ ∀ a ∈ f.asks, a.job = j →
      (a.failures.filter (!·.lost)).length < f.tooMany ∧ (a.failures.filter (·.lost)).length < f.mostLost := by
  rw [fill, (serveAll_ids ..).mem_iff, (serveAll_ids ..).mem_iff, onlyTried, giveUp_ids]
  simp only [List.mem_filter, ← gaveUp_false]
  grind

theorem specOf_specsOf {s : State ι} (h : Inv s) {q : Spec ι} {a : Ask} (hq : q ∈ s.queue) (e : q.id = a.job) :
    specOf (specsOf s) a = some q := by
  obtain ⟨q', hf⟩ : ∃ q', s.queue.find? (·.id == a.job) = some q' := by
    simpa [← Option.isSome_iff_exists] using ⟨q, hq, e⟩
  rw [specOf, specsOf, index_get, hf]
  grind [queue_unique]

theorem serveAll_blocked (specs : Specs ι) (L : Nat → Nat) (hL : ∀ t, 0 < L t) (f : Facts ι) (k : Option (Nat × Nat))
    (may : Ask → Node ι → Bool) : ∀ (asks : List Ask) (s : State ι), Inv s →
      (∀ a ∈ asks, ∀ q ∈ s.queue, q.id = a.job → specOf specs a = some q) → ∀ a ∈ asks,
      ∀ q ∈ (serveAll specs L f k may asks s).queue, q.id = a.job →
      ∀ nd ∈ able f k s.nodes a q, may a nd = true → fitsNow f (serveAll specs L f k may asks s) q nd = false
  | [], _, _, _, _, ha, _, _, _, _, _, _ => by simp at ha
  | b :: rest, s, h, hs, a, ha, q, hq, hqa, nd, hnd, hmay => by
    have h1 := serve_mono specs L f k may s b
    have h2 := serveAll_mono specs L f k may rest (serve specs L f k may s b)
    rcases List.mem_cons.mp ha with rfl | ha
    · refine Bool.eq_false_iff.mpr fun hf => ?_
      have hq1 := h2.2.1.subset hq
      have hqs := h1.2.1.subset hq1
      have hspec := hs a (by simp) q hqs hqa
      have hroom : nd ∈ withRoom f k (may a) s a q := List.mem_filter.mpr
        ⟨hnd, by simp [hmay, fitsNow_anti (h1.2.2.trans h2.2.2) hf]⟩
      cases hfav : favourite f s a q (withRoom f k (may a) s a q) with
      | none => simp [favourite_none hfav] at hroom
      | some m =>
        obtain ⟨hm, hr⟩ := List.mem_filter.mp (favourite_mem hfav)
        have hup := mem_able hm
        have := placeOn_accepts L h hqs hup.1 (by grind [canTake, shut]) (fitsNow_iff.mp (Bool.and_eq_true_iff.mp hr).1).1
        simp only [serve, hspec, hfav] at hq1
        exact this (List.mem_map_of_mem hq1)
    · exact serveAll_blocked specs L hL f k may rest _ (serve_inv specs h L hL f k may b)
        (fun a ha q hq => hs a (by simp [ha]) q (h1.2.1.subset hq)) a ha q hq hqa nd
        (by rw [h1.1]; exact hnd) hmay

/-- **A machine is left idle only to finish sooner.** After filling, a job still waiting fits on none of
the machines it may use beside the programs outside the pool, except where it should end later than on
the machine planned for it. -/
theorem fill_idle_only_to_finish_sooner {κ : Nat} {s : State (Fin κ)} (h : Inv s) (L : Nat → Nat) (hL : ∀ t, 0 < L t)
    (f : Facts (Fin κ)) {a : Ask} (ha : a ∈ f.asks) {q : Spec (Fin κ)} (hq : q ∈ (fill L f s).1.queue)
    (hqa : q.id = a.job) {nd : Node (Fin κ)} (hnd : nd ∈ able f (kept f s) s.nodes a q)
    (hsp : spared f (fill L f s).1 q nd = true) :
    ¬ Fits (fill L f s).1 q nd ∨ slower (fill L f s).2 a nd = true := by
  have hn : (onlyTried f s).nodes = s.nodes := (giveUp_mono _ s).1
  have hg : gaveUp f a = false := by
    cases hg : gaveUp f a with
    | false => rfl
    | true =>
      have hq := (serveAll_mono _ L _ _ _ _ _).2.1.subset ((serveAll_mono _ L _ _ _ _ _).2.1.subset hq)
      have := ((giveUp_ids q.id _ s).mp (List.mem_append_left _ (List.mem_map_of_mem hq))).2 a
        (List.mem_filter.mpr ⟨ha, hg⟩)
      exact absurd hqa.symm this
  have ht : a ∈ (inTurn (trying f)).map (·.2) :=
    (inTurn_perm (trying f)).symm.subset (List.mem_filter.mpr ⟨ha, by simp [hg]⟩)
  cases hs : slower (fill L f s).2 a nd with
  | true => exact .inr rfl
  | false =>
    have hi : Inv (onlyTried f s) := giveUp_inv _ s h
    have := serveAll_blocked _ L hL (trying f) (kept f s) _ _ _ (serveAll_inv _ L hL _ _ _ _ _ hi)
      (fun b _ q hq e => specOf_specsOf hi ((serveAll_mono _ L _ _ _ _ _).2.1.subset hq) e) a ht q hq hqa nd
      (by rw [(serveAll_mono _ L _ _ _ _ _).1]; exact hn ▸ hnd) (by simp [← hs, fill])
    exact .inl fun hf => Bool.eq_false_iff.mp this (fitsNow_iff.mpr ⟨hf, hsp⟩)

theorem guard_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  by_cases h : p <;> simp [guard, h]

theorem aim_none {κ : Nat} {specs : Specs (Fin κ)} {f : Facts (Fin κ)} {k : Option (Nat × Nat)} {s : State (Fin κ)} {a : Ask} (ho : overdue f a = true)
    (asks : List Ask) (ahead : List (Outlook κ)) (h : ∀ b ∈ asks, b.job = a.job → b = a) :
    goalOf (index (·.job) (aim specs f k s asks ahead)) a = none := by
  simp only [goalOf, index_get] at *
  induction asks generalizing ahead with
  | nil => rfl
  | cons b rest ih =>
    unfold aim; split
    · grind
    · rename_i hgoal
      simp only [goal, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_some] at hgoal
      grind

/-- **Nothing usable is left idle for an overdue job,** so waiting to finish sooner has a limit. -/
theorem fill_leaves_nothing_idle_when_overdue {κ : Nat} {s : State (Fin κ)} (h : Inv s) (L : Nat → Nat) (hL : ∀ t, 0 < L t)
    (f : Facts (Fin κ)) {a : Ask} (ha : a ∈ f.asks) (hu : ∀ b ∈ f.asks, b.job = a.job → b = a)
    (ho : a.submitted + f.patience ≤ f.now) {q : Spec (Fin κ)}
    (hq : q ∈ (fill L f s).1.queue) (hqa : q.id = a.job) {nd : Node (Fin κ)}
    (hnd : nd ∈ able f (kept f s) s.nodes a q) (hsp : spared f (fill L f s).1 q nd = true) :
    ¬ Fits (fill L f s).1 q nd := by
  refine (fill_idle_only_to_finish_sooner h L hL f ha hq hqa hnd hsp).resolve_right ?_
  have : goalOf (fill L f s).2 a = none :=
    aim_none (f := trying f) (decide_eq_true ho) _ _ fun b hb =>
      hu b (List.mem_filter.mp ((List.mergeSort_perm _ _).subset hb)).1
  simp [slower, this]

end Caribou
