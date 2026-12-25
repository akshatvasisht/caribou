"""Model-checks the protocol, then checks that breaking each rule is detected.
Needs Java. Usage: JAR=path/to/tla2tools.jar python3 run.py"""
import os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
JAR = os.path.abspath(os.environ.get("JAR", os.path.join(HERE, "tla2tools.jar")))

def tlc(module, spec, check, nodes=2, jobs=1, parts=1, tok=2, short=1, worker=2, coord=3, symm=True, without=None, joins=2, faults=("crash",), busy=None):
    ns, js = (["%s%d" % (c, i) for i in range(1, k + 1)] for c, k in (("n", nodes), ("j", jobs)))
    rules = ", ".join(f'"{r}"' for r in RULES if r != without)
    happen = ", ".join(f'"{f}"' for f in faults)
    wire = f"MaxJoin = {joins} Rules = {{{rules}}} Faults = {{{happen}}} Busy = {{{', '.join(ns[:busy])}}}" if module == "Wire" else ""
    cfg = f"""CONSTANTS Nodes = {{{', '.join(ns)}}} Jobs = {{{', '.join(js)}}}
  {' '.join(f'{x} = {x}' for x in ns + js)}
  ShortLease = {short} WorkerLease = {worker} CoordLease = {coord} MaxTok = {tok} MaxParts = {parts} {wire}
SPECIFICATION {spec}
{check}
CHECK_DEADLOCK FALSE
{'SYMMETRY Symm' if symm else ''}
"""
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "m.cfg")
        open(path, "w").write(cfg)
        r = subprocess.run(["java", "-XX:+UseParallelGC", "-Xmx2g", "-cp", JAR, "tlc2.TLC", "-workers", "2",
            "-metadir", os.path.join(d, "s"), "-noGenerateSpecTE", "-config", path, module + ".tla"],
            cwd=HERE, capture_output=True, text=True)
    out = r.stdout + r.stderr
    violated = "violated" in out
    if not violated and "No error has been found" not in out:
        sys.exit(out[-3000:])
    states = [l for l in out.splitlines() if "distinct states found" in l]
    return violated, states[-1] if states else ""

RULES = ("numbered", "from send", "listed", "ended", "stopped first", "never shorter")
SAFE, LIVE = "INVARIANT Safety", "PROPERTY NeverStranded"
MUST_HOLD = [
    ("safety, two jobs, whole machines", dict(jobs=2)),
    ("safety, two jobs, split jobs", dict(jobs=2, parts=2)),
    ("safety, three machines", dict(nodes=3, parts=1)),
    ("safety, three machines, split jobs", dict(nodes=3, parts=2)),
    ("safety, two jobs, longer leases", dict(jobs=2, worker=3, coord=4)),
    ("nothing stranded, whole machines", dict(spec="Fair", check=LIVE, symm=False)),
    ("nothing stranded, split jobs", dict(spec="Fair", check=LIVE, symm=False, parts=2)),
    ("safety, requests and replies lost, late or repeated", dict(module="Wire", spec="WSpec", worker=1, coord=2)),
    ("the same, longer leases", dict(module="Wire", spec="WSpec", tok=1, joins=1, worker=3, coord=4)),
    ("the same, with owners who return and leave", dict(module="Wire", spec="WSpec", tok=1, busy=1, joins=3, worker=1, coord=2, symm=False, faults=("owner",))),
    ("the same, with owners and crashes", dict(module="Wire", spec="WSpec", tok=1, joins=1, busy=1, symm=False, faults=("crash", "owner"))),
    ("the same, for a job in several parts", dict(module="Wire", spec="WSpec", tok=1, joins=1, parts=2, worker=1, coord=2)),
]
MUST_FAIL = [
    ("heartbeat renews what it did not list", dict(spec="FairRenewAll", check=LIVE, symm=False)),
    ("a machine forgotten with its work", dict(spec="SpecLeaveBusy", check="INVARIANT NoDoubleRun")),
    ("tokens lost on restart, split jobs", dict(spec="SpecLostTokens", check="INVARIANT OnlyWherePlaced", parts=2)),
    ("new work started before old work stops", dict(spec="SpecStartFirst", check="INVARIANT NoOverload", jobs=2)),
    ("reported before it stopped", dict(spec="SpecReportEarly", check="INVARIANT NoDoubleRun")),
    ("worker clock stops while the machine sleeps", dict(spec="SpecWorkerAsleep", check="INVARIANT NoDoubleRun")),
    ("no time passes for the coordinator", dict(spec="FairNoTime", check=LIVE, symm=False)),
    ("coordinator does not wait longer than the worker", dict(module="Caribou", check="INVARIANT NoDoubleRun", worker=2, coord=1)),
    ("late join accepted", dict(module="Wire", spec="WSpec", check="INVARIANT NoDoubleRun", without="numbered")),
    ("lease timed from the reply", dict(module="Wire", spec="WSpec", check="INVARIANT NoDoubleRun", without="from send")),
    ("started before a heartbeat listed it", dict(module="Wire", spec="WSpec", check="INVARIANT NoDoubleRun", without="listed")),
    ("a later lease ends earlier", dict(module="Wire", spec="WSpec", check="INVARIANT NoDoubleRun", without="never shorter", worker=3, coord=4, tok=1, joins=1)),
    ("an ended attempt started again", dict(module="Wire", spec="WSpec", check="INVARIANT StartOnce", without="ended")),
    ("late 'owner has left' accepted", dict(module="Wire", spec="WSpec", check="INVARIANT OwnerFirst", without="numbered", faults=("owner",))),
    ("owner's join sent before jobs stop", dict(module="Wire", spec="WSpec", check="INVARIANT NoDoubleRun", without="stopped first", faults=("owner",))),
]

def right(case):
    expected, module, name, kw = case
    violated, info = tlc(**(dict(module=module, spec="Spec", check=SAFE) | kw))
    print("ok   " if violated == expected else "WRONG", "fails as it should:" if expected else "holds:", name, "|", info, flush=True)
    return violated == expected

cases = [(False, "Caribou", *c) for c in MUST_HOLD] + [(True, "Broken", *c) for c in MUST_FAIL]
with ThreadPoolExecutor(max(1, os.cpu_count() // 2)) as pool:
    sys.exit(0 if all(list(pool.map(right, cases))) else 1)
