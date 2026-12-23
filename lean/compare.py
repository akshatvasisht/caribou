"""Gives the same seeded jobs to the kernel and to round-robin, on a machine with 16 cores and a slower
one with 8. Prints the mean and 95th percentile of seconds from submitted to finished. Fails if the
kernel's mean is worse than round-robin's by more than 5%. Run after changing how a machine is chosen:
python3 compare.py"""
import heapq, json, os, random, subprocess, sys
from multiprocessing import Pool
from statistics import mean

HERE = os.path.dirname(os.path.abspath(__file__))
SETTINGS = json.load(open(os.path.join(HERE, "..", "settings.json")))
CORES = {1: 16, 2: 8}
SEEDS, JOBS, COMMANDS = 16, 250, 12

def make_jobs(seed, load, slower, spread):
    r = random.Random(seed)
    commands = [(r.choice([20, 60, 120, 300, 900]), r.choice([1, 2, 4, 6])) for _ in range(COMMANDS)]
    gap = mean(s * c for s, c in commands) / ((CORES[1] + CORES[2] / slower) * load)
    now, jobs = 0, []
    for n in range(1, JOBS + 1):
        now += r.expovariate(1 / gap)
        command = r.randrange(COMMANDS)
        seconds, cores = commands[command]
        jobs.append({"id": n, "at": now, "command": command, "cores": cores, "who": r.randrange(4),
                     "seconds": seconds * r.lognormvariate(0, spread)})
    return jobs

class Kernel:
    def __init__(self):
        exe = os.path.join(HERE, ".lake/build/bin/poolkernel")
        self.process = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.state = None
        for n, cores in CORES.items():
            self.tell(0, {"type": "join", "node": {"id": n, "cap": [cores, JOBS, 0, 0, 0, JOBS], "mode": "up"}})
    def tell(self, now, event):
        line = json.dumps({"now": int(now * 1000), "state": self.state, "event": event})
        self.process.stdin.write(line + "\n")
        self.process.stdin.flush()
        self.state = json.loads(self.process.stdout.readline())["state"]
    def place(self, now, waiting, running, runs):
        asks = [{"job": j["id"], "who": j["who"], "since": 0, "only": None, "failed": [], "lastFailed": 0,
                 "erred": [], "overdue": now - j["at"] > SETTINGS["hold_after_minutes"] * 60,
                 "runs": [[m, sorted(int(s * 1000) for s in runs[j["command"], m])]
                          for m in CORES if (j["command"], m) in runs]} for j in waiting]
        self.tell(now, {"type": "fill", "facts": {
            "asks": asks, "placed": [j["who"] for j, _ in running.values()], "seen": [],
            "step": SETTINGS["load_step_percent"], "margin": SETTINGS["time_margin_percent"],
            "now": int(now * 1000), "pause": 0, "trouble": [], "tooMany": 1, "rest": 0}})
        return {a["spec"]["id"]: a["parts"][0]["node"] for a in self.state["alloc"]}

class RoundRobin:
    last = 0
    def tell(self, now, event):
        pass
    def place(self, now, waiting, running, runs):
        free = {m: c - sum(j["cores"] for j, on in running.values() if on == m) for m, c in CORES.items()}
        chosen = {}
        for job in waiting:
            able = [m for m in free if free[m] >= job["cores"]]
            if able:
                self.last = next((m for m in able if m > self.last), able[0])
                free[self.last] -= job["cores"]
                chosen[job["id"]] = self.last
        return chosen

def simulate(policy, jobs, slower):
    waiting, running, runs, ends, took, now = [], {}, {}, [], [], 0
    coming = list(reversed(jobs))
    while coming or ends:
        if ends and (not coming or ends[0][0] <= coming[-1]["at"]):
            now, n, seconds = heapq.heappop(ends)
            job, machine = running.pop(n)
            key = job["command"], machine
            runs[key] = (runs.get(key, []) + [seconds])[-SETTINGS["recent_runs"]:]
            took.append(now - job["at"])
            policy.tell(now, {"type": "complete", "job": n, "attempt": 0})
        else:
            job = coming.pop()
            now = job["at"]
            waiting.append(job)
            policy.tell(now, {"type": "submit", "job": {
                "id": job["id"], "demand": [job["cores"], 1, 0, 0, 0, 0], "each": [0, 0, 0, 0, 0, 1]}})
        chosen = policy.place(now, waiting, running, runs)
        for job in [j for j in waiting if j["id"] in chosen]:
            waiting.remove(job)
            running[job["id"]] = job, chosen[job["id"]]
            seconds = job["seconds"] * (slower if chosen[job["id"]] == 2 else 1)
            heapq.heappush(ends, (now + seconds, job["id"], seconds))
    assert len(took) == len(jobs)
    return mean(took), sorted(took)[int(0.95 * len(took))]

def compare(case):
    slower, load, spread = case
    scores = []
    for policy in (RoundRobin, Kernel):
        results = [simulate(policy(), make_jobs(s, load, slower, spread), slower) for s in range(SEEDS)]
        scores.append([mean(r[i] for r in results) for i in (0, 1)])
    (turns, turns95), (ours, ours95) = scores
    print(f"{slower}x slower, {load:.0%} busy, runs vary {spread:.0%}: "
          f"round-robin {turns:.0f}/{turns95:.0f}, kernel {ours:.0f}/{ours95:.0f}", flush=True)
    return ours <= turns * 1.05

if __name__ == "__main__":
    cases = [(s, l, v) for s in (1.3, 2, 4) for l in (0.3, 0.6, 0.85) for v in (0.1, 0.3)]
    with Pool(max(1, os.cpu_count() // 2)) as pool:
        sys.exit(not all(pool.map(compare, cases, chunksize=1)))
