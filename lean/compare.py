"""Two checks. First it gives the same seeded jobs to round-robin, to the kernel told no past runs of running jobs, so that it
never waits for a busy machine, and to the kernel. Prints the mean and 95th percentile of seconds from
submitted to finished. Fails if the kernel's mean is worse than round-robin's, or than its own without
waiting by more than 3%. Then it submits
a few jobs at once, each filling a machine, with run times known to 10%, and prints the finish time over
the least any schedule could need, `Sched.finish_floor`. It may be 5% worse than round-robin here.
Run after changing how a machine is chosen: python3 compare.py"""
import heapq, json, os, random, subprocess, sys
from multiprocessing import Pool
from statistics import mean

HERE = os.path.dirname(os.path.abspath(__file__))
SETTINGS = json.load(open(os.path.join(HERE, "..", "settings.json")))
SEEDS, JOBS, COMMANDS, BATCH = 40, 250, 12, 10
POLICIES = "round-robin", "never waits", "kernel"

def make_jobs(seed, cores_of, load, slower, spread):
    r = random.Random(seed)
    commands = [(r.choice([20, 60, 120, 300, 900]), r.choice([1, 2, 4, 6])) for _ in range(COMMANDS)]
    gap = mean(s * c for s, c in commands) / ((cores_of[1] + cores_of[2] / slower) * load)
    now, jobs = 0, []
    for n in range(1, JOBS + 1):
        now += r.expovariate(1 / gap)
        command = r.randrange(COMMANDS)
        seconds, cores = commands[command]
        jobs.append({"id": n, "at": now, "command": command, "cores": cores, "who": r.randrange(4),
                     "seconds": seconds * r.lognormvariate(0, spread)})
    return jobs

class Kernel:
    waits = True
    def __init__(self, cores_of):
        self.cores_of = cores_of
        exe = os.path.join(HERE, ".lake/build/bin/poolkernel")
        self.process = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.state = None
        self.since = {}
        for n, cores in cores_of.items():
            self.tell(0, {"type": "join", "node": {"id": n, "cap": [cores, JOBS, 0, 0, JOBS], "mode": "up"}})
    def closed(self, now, who):
        self.since[who] = int(now * 1000)
    def tell(self, now, event):
        for a in self.state["alloc"] if self.state else []:
            for part in a["parts"]:
                part["deadline"] = int(now * 1000) + 1  # every machine has just sent a heartbeat
        line = json.dumps({"now": int(now * 1000), "state": self.state, "event": event})
        self.process.stdin.write(line + "\n")
        self.process.stdin.flush()
        self.state = json.loads(self.process.stdout.readline())["state"]
    def place(self, now, waiting, running, runs):
        asks = [{"job": j["id"], "who": j["who"], "since": self.since.get(j["who"], 0), "only": None, "failures": [], "erred": [],
                 "submitted": int(j["at"] * 1000),
                 "runs": [[m, sorted(int(s * 1000) for s in runs[j["command"], m])]
                          for m in self.cores_of if (j["command"], m) in runs]} for j in waiting]
        going = [{"job": n, "who": j["who"], "placed": int(began * 1000),
                  "runs": sorted(int(s * 1000) for s in runs.get((j["command"], m), [])) if self.waits else []}
                 for n, (j, m, began) in running.items()]
        self.tell(now, {"type": "fill", "facts": {
            "asks": asks, "going": going, "trouble": [],
            "seen": [{"node": n, "quiet": 0, "busy": 0, "ram": None, "disk": None} for n in self.cores_of],
            "step": SETTINGS["load_step_percent"],
            "patience": SETTINGS["hold_after_minutes"] * 60000,
            "now": int(now * 1000), "silence": 0, "leastDisk": 0, "pause": 0, "tooMany": 1, "mostLost": 1,
            "rest": 0}})
        return {a["spec"]["id"]: a["parts"][0]["node"] for a in self.state["alloc"]}

class NeverWaits(Kernel):
    waits = False

class RoundRobin:
    last = 0
    def __init__(self, cores_of):
        self.cores_of = cores_of
    def tell(self, now, event):
        pass
    closed = tell
    def place(self, now, waiting, running, runs):
        free = {m: c - sum(j["cores"] for j, on, _ in running.values() if on == m)
                for m, c in self.cores_of.items()}
        chosen = {}
        for job in waiting:
            able = [m for m in free if free[m] >= job["cores"]]
            if able:
                self.last = next((m for m in able if m > self.last), able[0])
                free[self.last] -= job["cores"]
                chosen[job["id"]] = self.last
        return chosen

def simulate(policy, jobs, slower, known={}):
    waiting, running, runs, ends, took, now = [], {}, dict(known), [], [], 0
    coming = list(reversed(jobs))
    while coming or ends:
        if ends and (not coming or ends[0][0] <= coming[-1]["at"]):
            now, n, seconds = heapq.heappop(ends)
            job, machine, _ = running.pop(n)
            key = job["command"], machine
            runs[key] = (runs.get(key, []) + [seconds])[-SETTINGS["recent_runs"]:]
            took.append(now - job["at"])
            policy.tell(now, {"type": "complete", "job": n, "attempt": 0})
            policy.closed(now, job["who"])
        else:
            job = coming.pop()
            now = job["at"]
            waiting.append(job)
            policy.tell(now, {"type": "submit", "job": job["id"], "wish": {
                "given": [job["cores"], 1], "least": [0] * 5, "learned": [0] * 5,
                "each": [0, 0, 0, 0, 1], "only": None}})
        chosen = policy.place(now, waiting, running, runs)
        for job in [j for j in waiting if j["id"] in chosen]:
            waiting.remove(job)
            running[job["id"]] = job, chosen[job["id"]], now
            seconds = job["seconds"] * (slower if chosen[job["id"]] == 2 else 1)
            heapq.heappush(ends, (now + seconds, job["id"], seconds))
    assert len(took) == len(jobs)
    return mean(took), sorted(took)[int(0.95 * len(took))], max(took), now

def score(task):
    (cores, slower, load, spread), seed = task
    cores_of = dict(enumerate(cores, 1))
    jobs = make_jobs(seed, cores_of, load, slower, spread)
    return [simulate(policy(cores_of), jobs, slower) for policy in (RoundRobin, NeverWaits, Kernel)]

def over_floor(task):
    slower, seed = task
    r = random.Random(seed)
    usual = [r.choice([20, 60, 120, 300, 900]) for _ in range(BATCH)]
    jobs = [{"id": n, "at": 0, "command": n, "cores": 1, "who": 0, "seconds": s * r.lognormvariate(0, 0.1)}
            for n, s in enumerate(usual, 1)]
    known = {(n, m): [s * (slower if m == 2 else 1)] for n, s in enumerate(usual, 1) for m in (1, 2)}
    least = max(sum(j["seconds"] for j in jobs) / (1 + 1 / slower), max(j["seconds"] for j in jobs))
    return [simulate(policy({1: 1, 2: 1}), jobs, slower, known)[-1] / least
            for policy in (RoundRobin, NeverWaits, Kernel)]

if __name__ == "__main__":
    cases = [(c, s, l, 0.3) for c in ((16, 8), (8, 16)) for s in (1.3, 2, 4) for l in (0.3, 0.85)]
    failed = False
    with Pool(max(1, os.cpu_count() - 1)) as pool:
        scores = pool.map_async(score, [(c, seed) for c in cases for seed in range(SEEDS)], chunksize=1)
        speeds = 1, 1.3, 2, 4
        floors = pool.map(over_floor, [(s, seed) for s in speeds for seed in range(SEEDS)], chunksize=1)
        scores = scores.get()
    for n, (cores, slower, load, spread) in enumerate(cases):
        mine = scores[n * SEEDS:(n + 1) * SEEDS]
        means = [[mean(one[p][i] for one in mine) for i in (0, 1)] for p in range(len(POLICIES))]
        turns, never, ours = (m[0] for m in means)
        bad = ours > turns or ours > never * 1.03
        failed |= bad
        print(f"{cores[0]} cores and {cores[1]} {slower}x slower, {load:.0%} busy: "
              + ", ".join(f"{name} {m:.0f}/{m95:.0f}" for name, (m, m95) in zip(POLICIES, means))
              + (" TOO SLOW" if bad else ""))
    for n, slower in enumerate(speeds):
        mine = floors[n * SEEDS:(n + 1) * SEEDS]
        turns, never, ours = (mean(one[p] for one in mine) for p in range(len(POLICIES)))
        bad = ours > turns * 1.05 or ours > never * 1.03
        failed |= bad
        print(f"{BATCH} at once, {slower}x slower, over the least possible: "
              + ", ".join(f"{name} {m:.3f}" for name, m in zip(POLICIES, (turns, never, ours)))
              + (" TOO SLOW" if bad else ""))
    sys.exit(failed)
