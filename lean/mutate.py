"""Breaks the project on purpose, one way at a time. Every break must fail `lake build`.
Run after changing any definition: python3 mutate.py"""
import os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
K, P, O, C = "Kernel.lean", "Perf.lean", "Order.lean", "Config.lean"
MUTATIONS = [
    ("over-commit a machine", K, "(∀ nd ∈ s.nodes, Res.le (load (a :: s.alloc) nd.id) nd.cap)", "True"),
    ("place on a machine that is not up", K, "nd.id = p.node ∧ nd.mode = Mode.up)", "nd.id = p.node)"),
    ("accept a split smaller than the job", K, "  Res.le a.spec.demand (total a.parts) ∧\n  (∀ p", "  True ∧\n  (∀ p"),
    ("ignore per-machine needs, so local-only jobs can be rented", K, "  (∀ p ∈ a.parts, Res.le a.spec.each p.demand) ∧\n", "  True ∧\n"),
    ("reboot keeps old work", K, "let s₁ := doLeave s nd.id", "let s₁ := s"),
    ("heartbeat renews jobs it did not list", K, "if (a.spec.id, a.spec.attempts) ∈ running then", "if True then"),
    ("ignore the fencing token", K, "a.spec.id == jid && a.spec.attempts == att", "a.spec.id == jid"),
    ("requeue without a new token", K, "attempts := a.spec.attempts + 1 }", "attempts := a.spec.attempts }"),
    ("leases never expire", K, "a.parts.any (fun p => decide (p.deadline ≤ now))", "false"),
    ("only expire when every part is silent", K, "a.parts.any (fun p => decide (p.deadline ≤ now))", "a.parts.all (fun p => decide (p.deadline ≤ now))"),
    ("accept a duplicate job id", K, "if sp.id < s.next then s", "if False then s"),
    ("forget a machine that has work", K, "if s.alloc.any (onNode n) then s else doLeave s n", "doLeave s n"),
    ("cancel leaves the job running", K, "alloc := s.alloc.filter (fun a => a.spec.id != jid) }", "alloc := s.alloc }"),
    ("completing takes the job off the queue only", K, "{ s with alloc := rest }", "s"),
    ("forget the highest job number", K, "else { s with queue := s.queue ++ [{ sp with attempts := 0 }], next := sp.id + 1 }", "else { s with queue := s.queue ++ [{ sp with attempts := 0 }] }"),
    ("filling gives up after the first machine", K, "then tryJob L j ns s else", "then s else"),
    ("one submitter goes first every time", O, "turns (a.who :: placed) rest", "turns placed rest"),
    ("a submitter's jobs go longest first", O, "usual x ≤ usual y", "usual y ≤ usual x"),
    ("never start the longest job first", O, "if !stopped.contains a.who &&", "if false &&"),
    ("other submitters' jobs count as one's own", O, "(rest.filter (·.who == a.who)).map usual", "rest.map usual"),
    ("a shorter job starts first although the longest does not", O, "leaders machines (a.who :: stopped) rest", "leaders machines stopped rest"),
    ("a machine where it never finished counts as fastest", O, ".filter (!·.isEmpty)).map median", ").map median"),
    ("whoever just had a job closed goes first", O, "x.2.since ≤ y.2.since", "y.2.since ≤ x.2.since"),
    ("an overdue job is promised nothing", O, "guard (overdue f a && !pausing f a)", "guard false"),
    ("a promised machine takes other work", O, "m != nd.id || j == a.job", "m == m || j == a.job"),
    ("go back to where it failed", O, "a.failures.any (·.node == nd.id) || a.erred", "a.erred"),
    ("go back to where the same code went wrong", O, "a.erred.contains nd.id || resting", "resting"),
    ("ignore a machine in trouble", O, "a.erred.contains nd.id || resting f nd.id", "a.erred.contains nd.id"),
    ("doubt strands a job", O, "(!doubtful f a nd || !nodes.any fun m => canTake f a q m && !doubtful f a m)", "!doubtful f a nd"),
    ("try again at once", O, "decide (f.now < last + wait f.pause a.failures.length)", "false"),
    ("the wait has no limit", O, "pause * 2 ^ min n 6\n", "pause * 2 ^ n\n"),
    ("the wait does not grow", O, "pause * 2 ^ min n 6\n", "pause * 2 ^ min n 0\n"),
    ("a machine rests for ever", O, "f.tooMany ≤ jobs ∧ f.now < last + f.rest", "f.tooMany ≤ jobs"),
    ("promise the machine it failed on", O, "if trusted.isEmpty then kept else trusted", "kept"),
    ("promise while waiting to try again", O, "guard (overdue f a && !pausing f a)", "guard (overdue f a)"),
    ("ignore the machine that was named", O, "only.isNone || only == some nd.id", "true"),
    ("ignore memory used outside the pool", O, "m.ram.all (decide <| q.demand f.ram ≤ ·)", "true"),
    ("ignore a full disk", O, "m.disk.all (decide <| f.leastDisk ≤ ·)", "true"),
    ("use a machine that has gone quiet", O, "decide (m.quiet ≤ f.silence)", "true"),
    ("use a machine not heard from", O, "nd.mode == .up && answers f nd", "nd.mode == .up"),
    ("use a machine whose owner is there", O, "nd.mode == .up && answers f nd", "answers f nd"),
    ("promise a machine that has gone quiet", O, "ready f nd && couldRun a q nd\n    let", "couldRun a q nd\n    let"),
    ("no job is ever overdue", O, "decide (a.submitted + f.patience ≤ f.now)", "false"),
    ("give up one failure early", O, "f.tooMany ≤ failed.length ∨", "f.tooMany ≤ failed.length + 1 ∨"),
    ("fail for ever", O, "f.tooMany ≤ failed.length ∨ ", ""),
    ("be lost for ever", O, " ∨ f.mostLost ≤ lost.length", ""),
    ("count losses as failures", O, "f.tooMany ≤ failed.length", "f.tooMany ≤ a.failures.length"),
    ("keep a machine clear for a job given up", O, "promise (trying f) (onlyTried f s)", "promise f s"),
    ("call a job that waits its turn too big", O, "then .pausing", "then .tooBig"),
    ("book more than what was given", O, "(w.given i).getD (", "Nat.max ((w.given i).getD 0) ("),
    ("book less than the least", O, "(Nat.max (w.least i) (Nat.min", "(Nat.max 0 (Nat.min"),
    ("book more than a machine has", O, "Nat.min (w.learned i) (cap i)", "w.learned i"),
    ("book from two machines at once", O, "mayUse w.only nd && decide (Res.le (Res.max (w.upTo nd.cap) w.each) nd.cap)", "mayUse w.only nd"),
    ("book for a machine it may not use", O, "mayUse w.only nd && decide", "decide"),
    ("book the least memory", O, "y ram < x ram", "x ram < y ram"),
    ("book too few cores", O, "y cores ≤ x cores", "x cores ≤ y cores"),
    ("take the GPU machine first", O, "(wastesGpu f q nd).toNat", "(!wastesGpu f q nd).toNat"),
    ("ignore what is booked", O, "Nat.max reported (load s.alloc nd.id f.cores * 100 / nd.cap f.cores)", "reported"),
    ("ignore what is reported", O, "Nat.max reported (load", "Nat.max 0 (load"),
    ("ignore past runs", O, "(Plan.pick f.margin (fun nd => median (past a nd)) timed).or free.head?", "free.head?"),
    ("ignore the margin", O, "Plan.pick f.margin (fun", "Plan.pick 0 (fun"),
    ("never try another idle machine", O, "untried nd && free", "false && free"),
    ("try a busier machine because it is new", O, "untried nd && free.head?.any (nicer f s q nd ·)", "untried nd"),
    ("a machine where it never finished counts as new", O, "a.runs.all (·.1 != nd.id)", "(past a nd).isEmpty"),
    ("never wait for a faster machine", O, "return ⟨a.job, nd.id, run⟩", "none"),
    ("wait although overdue", O, "guard !overdue f a\n", ""),
    ("wait for a machine with room", O, "  if Res.le (Res.add (need q) (load s.alloc nd.id)) nd.cap then none else\n", ""),
    ("wait to gain less than the margin", O, "(room + queued + run) * (100 + f.margin)", "(room + queued + run) * 100"),
    ("ignore how long the room takes", O, "(room + queued + run)", "(queued + run)"),
    ("ignore the jobs already waiting", O, "(room + queued + run)", "(room + run)"),
    ("a waiting job is not counted", O, "rest (w :: ahead) s", "rest ahead s"),
    ("wait where it never finished", O, "guard !(past a nd).isEmpty", "guard true"),
    ("wait before trying the free machine", O, "guard !(past a here).isEmpty", "guard true"),
    ("time left ignores the time so far", O, "some (median longer - ran)", "some (median longer)"),
    ("time left counts runs already outlasted", O, "g.runs.filter (ran < ·)", "g.runs"),
    ("a job that outlasts its past is about to end", O, "then some ran", "then some 0"),
    ("a job with no past is about to end", O, "if g.runs.isEmpty then none", "if g.runs.isEmpty then some 0"),
    ("count on room nobody gives back", O, "g.job == al.spec.id && ", ""),
    ("say every waiting job is too big", O, "s.nodes.all fun nd => !couldRun a q nd", "s.nodes.any fun nd => !couldRun a q nd"),
    ("prefer the slower option", P, "if f o * (100 + m) ≤ f best * 100 then o else best", "if f best * 100 ≤ f o * (100 + m) then o else best"),
    ("skip the last layer count when splitting", P, "(List.range (n + 1))", "(List.range n)"),
    ("lease margin reversed", P, "L * M * b + σ * a * b ≤ (L + δ) * M * a", "(L + δ) * M * a ≤ L * M * b + σ * a * b"),
    ("no wait before handing a job on", C, "extraWait : Nat := 2 * 60 * 1000", "extraWait : Nat := 0"),
    ("a margin smaller than the error", C, "margin : Nat := 21", "margin : Nat := 20"),
    ("heartbeat slower than the lease", C, "heartbeat : Nat := 30 * 1000", "heartbeat : Nat := 30 * 60 * 1000"),
    ("a proof left as sorry", K, "theorem empty_inv : Inv (State.empty : State ι) := by\n  constructor <;> simp [State.empty, State.ids]", "theorem empty_inv : Inv (State.empty : State ι) := sorry"),
    ("a new axiom", P, "namespace Plan\n", "namespace Plan\naxiom cheat : False\ntheorem free : 1 = 2 := cheat.elim\n"),
    ("a false theorem", P, "namespace Plan\n", "namespace Plan\ntheorem bad : 1 = 2 := by decide\n"),
]

def builds(d):
    r = subprocess.run(["lake", "build"], cwd=d, capture_output=True, text=True)
    if r.returncode and "-v" in sys.argv:
        print("\n".join(l[:150] for l in r.stdout.splitlines() if l.startswith("error"))[:400])
    return r.returncode == 0

with tempfile.TemporaryDirectory() as d:
    for f in os.listdir(HERE):
        if f.endswith((".lean", ".toml")) or f == "lean-toolchain":
            shutil.copy(os.path.join(HERE, f), d)
    # Linters off, so that a break is caught by a proof and not by an unused-variable warning.
    with open(os.path.join(d, "lakefile.toml")) as fh:
        toml = fh.read()
    with open(os.path.join(d, "lakefile.toml"), "w") as fh:
        fh.write(toml.replace("[leanOptions]\n", "[leanOptions]\nlinter.all = false\n"))
    if not builds(d):
        sys.exit("the unmodified project does not build")

    def survives(mutation):
        name, f, old, new = mutation
        src = open(os.path.join(d, f)).read()
        assert src.count(old) == 1, f"pattern for '{name}' occurs {src.count(old)} times in {f}"
        with tempfile.TemporaryDirectory() as mine:
            shutil.copytree(d, mine, dirs_exist_ok=True)
            open(os.path.join(mine, f), "w").write(src.replace(old, new))
            survived = builds(mine)
        print("SURVIVED" if survived else "caught  ", name, flush=True)
        return survived

    with ThreadPoolExecutor(max(1, os.cpu_count() // 2)) as pool:
        survived = sum(pool.map(survives, MUTATIONS))
sys.exit(f"{survived} survived" if survived else 0)
