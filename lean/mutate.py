"""Breaks the project on purpose, one way at a time. Every break must fail `lake build`.
Run after changing any definition: python3 mutate.py"""
import os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
K, P, O, C, M = "Kernel.lean", "Perf.lean", "Order.lean", "Config.lean", "Main.lean"
MUTATIONS = [
    ("over-commit a machine", K, "(∀ nd ∈ s.nodes, Res.le (load (a :: s.alloc) nd.id) nd.cap)", "True"),
    ("place on a machine that is not up", K, "nd.id = p.node ∧ nd.mode = Mode.up)", "nd.id = p.node)"),
    ("accept a split smaller than the job", K, "  Res.le a.spec.demand (total a.parts) ∧\n  (∀ p", "  True ∧\n  (∀ p"),
    ("ignore per-machine needs, so local-only jobs can be rented", K, "  (∀ p ∈ a.parts, Res.le a.spec.each p.demand) ∧\n", "  True ∧\n"),
    ("reboot keeps old work", K, "let s₁ := doLeave s nd.id", "let s₁ := s"),
    ("heartbeat renews jobs it did not list", K, "if (a.spec.id, a.spec.attempts) ∈ held ∧ p.node = nid then", "if p.node = nid then"),
    ("a heartbeat renews nothing", K, "then max p.deadline (s.clock + L (s.clock - a.since))\n", "then max p.deadline (0 * L (s.clock - a.since))\n"),
    ("the program grants the worker's lease", M, "pure (step coordinatorLease s e, told)", "pure (step workerLease s e, told)"),
    ("the program forgets that it was away", M, "then step coordinatorLease s (.away now) else s", "then s else s"),
    ("time the coordinator was away counts", K, "p.deadline + (now - s.clock)", "p.deadline + (if now ≤ s.clock then 1 else 0)"),
    ("ignore the fencing token", K, "a.spec.id == jid && a.spec.attempts == att", "a.spec.id == jid"),
    ("requeue without a new token", K, "attempts := a.spec.attempts + 1 }", "attempts := a.spec.attempts }"),
    ("a job taken back may leave the owner's machines", K, "attempts := a.spec.attempts + 1 }", "attempts := a.spec.attempts + 1, each := Res.zero }"),
    ("leases never expire", K, "a.parts.any (fun p => decide (p.deadline ≤ now))", "false"),
    ("only expire when every part is silent", K, "a.parts.any (fun p => decide (p.deadline ≤ now))", "a.parts.all (fun p => decide (p.deadline ≤ now))"),
    ("accept a duplicate job id", K, "if sp.id < s.next then s", "if False then s"),
    ("forget a machine that has work", K, "if s.alloc.any (onNode n) then s else doLeave s n", "doLeave s n"),
    ("cancel leaves the job running", K, "alloc := s.alloc.filter (fun a => a.spec.id != jid) }", "alloc := s.alloc }"),
    ("completing takes the job off the queue only", K, "{ s with alloc := s.alloc.filter (!isAttempt jid att ·) }", "s"),
    ("forget the highest job number", K, "else { s with queue := s.queue ++ [{ sp with attempts := 0 }], next := sp.id + 1 }", "else { s with queue := s.queue ++ [{ sp with attempts := 0 }] }"),
    ("one submitter goes first every time", O, "turns (placed.add a.who) rest", "turns placed rest"),
    ("a submitter never has more than one turn", O, "m.insert who (m.getD who 0 + 1)", "m.insert who 1"),
    ("the longest job goes first", O, "max 1 (usual x) ≤ (f.now - x.submitted) * max 1 (usual y)", "max 1 (usual y) ≤ (f.now - x.submitted) * max 1 (usual x)"),
    ("a long job waits behind every short one", O, "(f.now - y.submitted) * max 1 (usual x) ≤ (f.now - x.submitted) * max 1 (usual y)", "max 1 (usual x) ≤ max 1 (usual y)"),
    ("a machine where it never finished counts as fastest", O, ".filter (!·.isEmpty)).map median", ").map median"),
    ("the newest overdue job is promised a machine", O, "f.asks.findSome? fun a => do", "f.asks.reverse.findSome? fun a => do"),
    ("an overdue job is promised nothing", O, "guard (overdue f a && !pausing f a)", "guard false"),
    ("a promised machine takes other work", O, "m != nd.id || j == a.job", "m == m || j == a.job"),
    ("go back to where it failed", O, "!(counted (a.failures.filter (·.node == nd.id))).isEmpty || a.erred", "a.erred"),
    ("no loss ever counts", O, "l.eraseP (·.lost)", "l.filter (!·.lost)"),
    ("the first loss counts", O, "l.eraseP (·.lost)", "l"),
    ("go back to where the same code went wrong", O, "a.erred.contains nd.id || resting", "resting"),
    ("ignore a machine in trouble", O, "a.erred.contains nd.id || resting f nd.id", "a.erred.contains nd.id"),
    ("doubt strands a job", O, "if nodes.any p then nodes.filter p else nodes", "nodes.filter p"),
    ("try again at once", O, "decide (f.now < last + wait f.pause (counted a.failures).length)", "false"),
    ("the wait has no limit", O, "pause * 2 ^ min n 6\n", "pause * 2 ^ n\n"),
    ("a GPU machine is kept clear for a job that needs none", O, "prefer (!wastesGpu f q ·) (suited f s.nodes a q)", "suited f s.nodes a q"),
    ("the first machine is kept clear, not the one with the least work", O, ".minOn? (backlog f s)", ".head?"),
    ("the wait counts from the first failure", O, "(a.failures.map (·.time)).foldl max 0", "((a.failures.map (·.time)).head?.getD 0)"),
    ("a job usually takes as long as where it is slowest", O, ".map median).min?.getD 0", ".map median).max?.getD 0"),
    ("the first run says which machine is fastest", O, "then some (median (past a nd))", "then (past a nd).head?"),
    ("small differences in load count", O, "nd.cap f.cores) / f.step", "nd.cap f.cores) / 1"),
    ("a small part of a machine is nothing", O, "(part i * time + nd.cap i - 1) / nd.cap i", "part i * time / nd.cap i"),
    ("say all are shut when one is", O, "closed.length = could.length then", "!closed.isEmpty then"),
    ("mistake memory for disk", O, "then some .memory", "then some .disk"),
    ("mistake the owner for silence", O, "nd.mode != .up then some .owner", "nd.mode != .up then some .silent"),
    ("say it waits for a machine when the other has no room", O, "fitsNow f s q nd && slower goals a nd", "slower goals a nd"),
    ("the wait does not grow", O, "pause * 2 ^ min n 6\n", "pause * 2 ^ min n 0\n"),
    ("a machine rests for ever", O, "f.tooMany ≤ jobs ∧ f.now < last + f.rest", "f.tooMany ≤ jobs"),
    ("use or promise a doubtful machine while another is open", O, "prefer (!doubtful f a ·) (nodes.filter (canTake f a q))", "nodes.filter (canTake f a q)"),
    ("promise while waiting to try again", O, "guard (overdue f a && !pausing f a)", "guard (overdue f a)"),
    ("ignore which machines it may use", O, "only.all (·.contains nd.id)", "true"),
    ("ignore memory used outside the pool", O, "m.ram.all (decide <| q.demand f.ram ≤ ·)", "true"),
    ("ignore a full disk", O, "m.disk.all (decide <| f.leastDisk ≤ ·)", "true"),
    ("use a machine that has gone quiet", O, "decide (m.quiet ≤ f.silence)", "true"),
    ("use a machine not heard from", O, "  else if !answers f nd then some .silent\n", ""),
    ("use a drained machine", O, "if f.drained.contains nd.id then some .drained\n  else ", ""),
    ("say that a drained machine's owner is there", O, "then some .drained", "then some .owner"),
    ("use a machine whose owner is there", O, "if nd.mode != .up then some .owner\n  else if !answers", "if !answers"),
    ("use or promise a machine that cannot take the job now", O, "nodes.filter (canTake f a q)", "nodes.filter (couldRun a q)"),
    ("count on the same free memory twice", O, "q.demand f.ram + booked f.ram ≤ ·", "q.demand f.ram ≤ ·"),
    ("say nothing of a machine that is shut", O, "then .shut closed", "then .room"),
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
    ("refuse a job that one machine could run", O, "!could.any fun nd", "!could.all fun nd"),
    ("accept a job that no machine could run", O, "!could.isEmpty && !could.any", "false && !could.any"),
    ("refuse a job before its machine has joined", O, "!could.isEmpty && !could.any", "!could.any"),
    ("take the GPU machine first", O, "let gpu (nd : Node ι) := (wastesGpu f q nd).toNat", "let gpu (nd : Node ι) := (!wastesGpu f q nd).toNat"),
    ("plan for the GPU machine of two that are as fast", O, "2 * done + (wastesGpu f q nd).toNat", "done"),
    ("plan for the busier of two machines that are as fast", O, "=> decide (level f s x ≤ level f s y)", "=> true"),
    ("rank the machines again for each job", O, "let nodes := able f kept s.nodes a q\n", "let nodes := ranked f s q (able f kept s.nodes a q)\n"),
    ("ignore what is booked", O, "Nat.max reported (load s.alloc nd.id f.cores * 100 / nd.cap f.cores)", "reported"),
    ("ignore what is reported", O, "Nat.max reported (load", "Nat.max 0 (load"),
    ("ignore past runs on a GPU machine for a job that needs none", O, "if !(past a nd).isEmpty then", "if !(past a nd).isEmpty && !wastesGpu f q nd then"),
    ("ignore past runs", O, "(timed.minOn? fun nd => (expected f s a q nd).getD 0).or\n    ((new.find?", "none.or\n    ((new.find?"),
    ("guess the same time on every machine", O, "times.map (· * m.speed)", "times"),
    ("guess that a faster machine takes longer", O, "(· / max 1 nd.speed)", "(· * nd.speed)"),
    ("guess although it ran there", O, "else if !untried a nd || wastesGpu f q nd", "else if wastesGpu f q nd"),
    ("guess from the slowest run", O, "work.min?", "work.max?"),
    ("guess that a GPU machine is faster for a job that needs none", O, "!untried a nd || wastesGpu f q nd then none", "!untried a nd then none"),
    ("plan before the command ran on every machine", O, "  guard (nodes.all fun nd => !untried a nd || wastesGpu f q nd)\n", ""),
    ("try a GPU machine first because it is fast", O, "let new := prefer (!wastesGpu f q ·) free", "let new := free"),
    ("send a new command to a slow machine", O, "other.speed * (100 - f.step) ≤ nd.speed * 100", "true"),
    ("send a new command to a busy machine that is hardly faster", O, "other.speed * (100 - f.step) ≤", "other.speed * 100 ≤"),
    ("plan the shortest job first", O, "usual y ≤ usual x", "usual x ≤ usual y"),
    ("hold an overdue job for the plan", O, "  guard !overdue f a\n", ""),
    ("plan for a machine where it never finished", O, "    guard !(past a nd).isEmpty\n", ""),
    ("wait behind work of unknown length", O, "let free ← opens f q nd o.endings", "let free := (opens f q nd o.endings).getD 0"),
    ("wait for memory that is used outside the pool", O, "fitsBeside f (e.2[·]) q nd", "decide (Res.le (Res.add (need q) (e.2[·])) nd.cap)"),
    ("guess how long unknown work takes", O, "!g.runs.isEmpty && here", "here"),
    ("plan as if there were room now", O, "max o.done free", "o.done"),
    ("plan as if nothing were running", O, "⟨nd.id, backlog f s nd, ", "⟨nd.id, 0, "),
    ("plan as if nothing else were planned", O, "if o.node = g.node then o.done + more else o.done", "o.done"),
    ("plan as if a machine were empty once a job ends", O, "decide (e ≤ t)) nd.id)", "decide (e ≤ t)) (nd.id + 1))"),
    ("count on room nobody gives back", O, "j == al.spec.id && ", ""),
    ("only cores make a machine busy", O, "max (of f.cores) (max (of f.gpu) (of f.ram))", "of f.cores"),
    ("start on a slower machine than planned", O, "g.node != nd.id && decide (g.done < median (past a nd))", "false"),
    ("leave a machine idle that would finish it in time", O, "decide (g.done < median (past a nd))", "true"),
    ("never use what the plan leaves over", O, "(serveAll specs L f k (fun a nd => !slower goals a nd) asks (serveAll specs L f k (planned goals) asks s), goals)", "(serveAll specs L f k (planned goals) asks s, goals)"),
    ("say it waits for a machine when none has room", O, ".filter fun _ => held", ".filter fun _ => true"),
    ("time left ignores the time so far", O, "else median longer - ran", "else median longer"),
    ("a job that outlasts its past is about to end", O, "then ran else", "then 0 else"),
    ("time left counts runs already outlasted", O, "g.runs.filter (ran < ·)", "g.runs"),
    ("say every waiting job is too big", O, "&& could.isEmpty then", "&& could.length < s.nodes.length then"),
    ("lease margin reversed", P, "L * M * b + σ * a * b ≤ (L + δ) * M * a", "(L + δ) * M * a ≤ L * M * b + σ * a * b"),
    ("the kernel does not wait longer than the worker", C, "Nat := workerLease age + extraWait", "Nat := workerLease age"),
    ("the lease grows without end", C, "(min age longestLease)", "age"),
    ("a job that has just started has no lease", C, "max extraWait (", "max 0 ("),
    ("a later lease ends sooner", K, "then max p.deadline (s.clock + L (s.clock - a.since))\n", "then s.clock + L (s.clock - a.since)\n"),
    ("the lease does not go by how long the job has run", K, "(s.clock + L (s.clock - a.since))\n", "(s.clock + L 0)\n"),
    ("no wait before handing a job on", C, "extraWait : Nat := 2 * 60 * 1000", "extraWait : Nat := 0"),
    ("a hung worker's jobs outlive its lease", C, "hangLimit : Nat := 50 * 1000", "hangLimit : Nat := 60 * 1000"),
    ("an idle coordinator counts as hung", C, "hangLimit : Nat := 50 * 1000", "hangLimit : Nat := 30 * 1000"),
    ("heartbeat slower than the lease", C, "heartbeat : Nat := 30 * 1000", "heartbeat : Nat := 30 * 60 * 1000"),
    ("a proof left as sorry", K, "theorem empty_inv : Inv (State.empty : State ι) := by\n  constructor <;> simp [State.empty, State.ids]", "theorem empty_inv : Inv (State.empty : State ι) := sorry"),
    ("a new axiom", P, "namespace Lease\n", "namespace Lease\naxiom cheat : False\ntheorem free : 1 = 2 := cheat.elim\n"),
    ("a false theorem", P, "namespace Lease\n", "namespace Lease\ntheorem bad : 1 = 2 := by decide\n"),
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
