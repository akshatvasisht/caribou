"""Breaks the project on purpose, one way at a time. Every break must fail `lake build`.
Run after changing any definition: python3 mutate.py"""
import os, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
K, P, C = "Kernel.lean", "Perf.lean", "Config.lean"
MUTATIONS = [
    ("over-commit a machine", K, "(∀ nd ∈ s.nodes, Res.le (load (a :: s.alloc) nd.id) nd.cap)", "True"),
    ("place on a machine that is not up", K, "nd.id = p.node ∧ nd.mode = Mode.up)", "nd.id = p.node)"),
    ("accept a split smaller than the job", K, "  Res.le a.spec.demand (total a.parts) ∧\n  (∀ p", "  True ∧\n  (∀ p"),
    ("ignore per-machine needs, so local-only jobs can be rented", K, "  (∀ p ∈ a.parts, Res.le a.spec.each p.demand) ∧\n", "  True ∧\n"),
    ("owner returns but work stays", K, "let s₁ := evict s (onNode nid)\n  { s₁ with nodes := setMode", "let s₁ := s\n  { s₁ with nodes := setMode"),
    ("reboot keeps old work", K, "let s₁ := doLeave s nd.id", "let s₁ := s"),
    ("heartbeat renews jobs it did not list", K, "if (a.spec.id, a.spec.attempts) ∈ running then", "if True then"),
    ("ignore the fencing token", K, "a.spec.id == jid && a.spec.attempts == att", "a.spec.id == jid"),
    ("requeue without a new token", K, "attempts := a.spec.attempts + 1 }", "attempts := a.spec.attempts }"),
    ("leases never expire", K, "a.parts.any (fun p => decide (p.deadline ≤ now))", "false"),
    ("only expire when every part is silent", K, "a.parts.any (fun p => decide (p.deadline ≤ now))", "a.parts.all (fun p => decide (p.deadline ≤ now))"),
    ("accept a duplicate job id", K, "if sp.id ∈ s.ids then s", "if False then s"),
    ("cancel leaves the job running", K, "alloc := s.alloc.filter (fun a => a.spec.id != jid)\n", "alloc := s.alloc\n"),
    ("cancel forgets the job", K, "             done := jid :: s.done }\n  else s", "             done := s.done }\n  else s"),
    ("filling gives up after the first machine", K, "then tryJob L j ns s else", "then s else"),
    ("prefer the slower option", P, "if f o * (100 + m) ≤ f best * 100 then o else best", "if f best * 100 ≤ f o * (100 + m) then o else best"),
    ("skip the last layer count when splitting", P, "(List.range (n + 1))", "(List.range n)"),
    ("lease margin reversed", P, "L * M * b + σ * a * b ≤ (L + δ) * M * a", "(L + δ) * M * a ≤ L * M * b + σ * a * b"),
    ("no wait before handing a job on", C, "extraWait : Nat := 2 * 60 * 1000", "extraWait : Nat := 0"),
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
    survived = 0
    for name, f, old, new in MUTATIONS:
        path = os.path.join(d, f)
        src = open(path).read()
        assert src.count(old) == 1, f"pattern for '{name}' occurs {src.count(old)} times in {f}"
        open(path, "w").write(src.replace(old, new))
        ok = builds(d)
        survived += ok
        print("SURVIVED" if ok else "caught  ", name, flush=True)
        open(path, "w").write(src)
sys.exit(f"{survived} survived" if survived else 0)
