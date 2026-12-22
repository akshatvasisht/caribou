"""Model-checks the protocol, then checks that breaking each rule is detected.
Needs Java. Usage: JAR=path/to/tla2tools.jar python3 run.py"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
JAR = os.path.abspath(os.environ.get("JAR", os.path.join(HERE, "tla2tools.jar")))

def tlc(module, spec, check, nodes=2, jobs=1, parts=1, tok=2, worker=1, coord=2, symm=True, without=None):
    ns, js = (["%s%d" % (c, i) for i in range(1, k + 1)] for c, k in (("n", nodes), ("j", jobs)))
    rules = ", ".join(f'"{r}"' for r in RULES if r != without)
    wire = f"MaxJoin = 2 Rules = {{{rules}}}" if module == "Wire" else ""
    cfg = f"""CONSTANTS Nodes = {{{', '.join(ns)}}} Jobs = {{{', '.join(js)}}}
  {' '.join(f'{x} = {x}' for x in ns + js)}
  WorkerLease = {worker} CoordLease = {coord} MaxTok = {tok} MaxParts = {parts} {wire}
SPECIFICATION {spec}
{check}
CHECK_DEADLOCK FALSE
{'SYMMETRY Symm' if symm else ''}
"""
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "m.cfg")
        open(path, "w").write(cfg)
        r = subprocess.run(["java", "-XX:+UseParallelGC", "-cp", JAR, "tlc2.TLC", "-workers", "auto",
            "-metadir", os.path.join(d, "s"), "-noGenerateSpecTE", "-config", path, module + ".tla"],
            cwd=HERE, capture_output=True, text=True)
    out = r.stdout + r.stderr
    violated = "violated" in out
    if not violated and "No error has been found" not in out:
        sys.exit(out[-3000:])
    states = [l for l in out.splitlines() if "distinct states found" in l]
    return violated, states[-1] if states else ""

RULES = ("numbered", "from send", "listed")
SAFE, LIVE = "INVARIANT Safety", "PROPERTY NeverStranded"
MUST_HOLD = [
    ("safety, two jobs, whole machines", dict(jobs=2)),
    ("safety, two jobs, split jobs", dict(jobs=2, parts=2)),
    ("safety, three machines", dict(nodes=3, parts=1)),
    ("safety, three machines, split jobs", dict(nodes=3, parts=2)),
    ("safety, two jobs, longer leases", dict(jobs=2, worker=2, coord=3)),
    ("nothing stranded, whole machines", dict(spec="Fair", check=LIVE, symm=False)),
    ("nothing stranded, split jobs", dict(spec="Fair", check=LIVE, symm=False, parts=2)),
    ("safety, requests and replies lost, late or repeated", dict(module="Wire", spec="WSpec")),
]
MUST_FAIL = [
    ("heartbeat renews what it did not list", dict(spec="FairRenewAll", check=LIVE, symm=False)),
    ("owner reported before jobs stop", dict(spec="SpecEarlyOwner", check="INVARIANT NoDoubleRun")),
    ("tokens lost on restart, split jobs", dict(spec="SpecLostTokens", check="INVARIANT OnlyWherePlaced", parts=2)),
    ("new work started before old work stops", dict(spec="SpecStartFirst", check="INVARIANT NoOverload", jobs=2)),
    ("an ended attempt started again", dict(spec="SpecStartAgain", check="INVARIANT StartOnce")),
    ("worker clock stops while the machine sleeps", dict(spec="SpecWorkerAsleep", check="INVARIANT NoDoubleRun")),
    ("coordinator clock set back", dict(spec="FairClockSetBack", check=LIVE, symm=False)),
    ("coordinator does not wait longer than the worker", dict(module="Pool", check="INVARIANT NoDoubleRun", worker=2, coord=1)),
    ("late join accepted", dict(module="Wire", spec="WSpec", check="INVARIANT NoDoubleRun", without="numbered")),
    ("lease timed from the reply", dict(module="Wire", spec="WSpec", check="INVARIANT NoDoubleRun", without="from send")),
    ("started before a heartbeat listed it", dict(module="Wire", spec="WSpec", check="INVARIANT NoDoubleRun", without="listed")),
]

bad = 0
for expected, module, cases in ((False, "Pool", MUST_HOLD), (True, "Broken", MUST_FAIL)):
    for name, kw in cases:
        a = dict(module=module, spec="Spec", check=SAFE) | kw
        violated, info = tlc(**a)
        ok = violated == expected
        bad += not ok
        print("ok   " if ok else "WRONG", "fails as it should:" if expected else "holds:", name, "|", info, flush=True)
sys.exit(1 if bad else 0)
