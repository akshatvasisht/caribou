"""Gives the same seeded jobs to a simple rule, the fastest machine with room, and to the kernel. First a steady stream
of repeated commands, each of which suits some machines better than their speed says: prints the mean and 95th percentile
of seconds from submitted to finished. Then batches that fill mixed machines, with run times known to 10% or 50%: prints
the finish time over the least any schedule could need, and the mean. Fails if the kernel's mean is worse than the simple
rule's over all streams together or in a batch, or if a batch ends later.
Run after changing how a machine is chosen: python3 compare.py"""
import heapq, json, os, random, subprocess, sys
from multiprocessing import Pool
from statistics import mean

HERE = os.path.dirname(os.path.abspath(__file__))
SETTINGS = json.load(open(os.path.join(HERE, "..", "defaults.json")))
SEEDS, JOBS, COMMANDS = 40, 250, 12
POLICIES = "fastest", "kernel"
NOTHING = {"cores": 0, "ram_mb": 0, "vram_mb": 0, "local": 0}

def make_jobs(seed, cores_of, load, slower, spread):
    r = random.Random(seed)
    commands = [(r.choice([20, 60, 120, 300, 900]), r.choice([1, 2, 4, 6])) for _ in range(COMMANDS)]
    suits = [{1: r.lognormvariate(0, spread), 2: slower * r.lognormvariate(0, spread)} for _ in range(COMMANDS)]
    gap = mean(s * c for s, c in commands) / ((cores_of[1] + cores_of[2] / slower) * load)
    now, jobs = 0, []
    for n in range(1, JOBS + 1):
        now += r.expovariate(1 / gap)
        command = r.randrange(COMMANDS)
        seconds, cores = commands[command]
        seconds *= r.lognormvariate(0, spread)
        jobs.append({"id": n, "at": now, "command": command, "cores": cores, "who": r.randrange(4),
                     "seconds": {m: seconds * times for m, times in suits[command].items()}})
    return jobs

class Kernel:
    def __init__(self, cores_of, speed):
        self.cores_of = cores_of
        exe = os.path.join(HERE, ".lake/build/bin/cariboukernel")
        self.process = subprocess.Popen([exe], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
        self.state = {"nodes": [], "queue": [], "alloc": [], "next": 0, "clock": 0}
        for n, cores in cores_of.items():
            cap = {"cores": cores, "ram_mb": JOBS, "vram_mb": 0, "local": JOBS}
            self.tell(0, {"type": "join", "node": {"id": n, "cap": cap, "mode": "up", "speed": speed[n]}})
    def stop(self):
        self.process.stdin.close()
        self.process.wait()
    def tell(self, now, event):
        for a in self.state["alloc"]:
            for part in a["parts"]:
                part["deadline"] = int(now * 1000) + 1  # every machine has just sent a heartbeat
        line = json.dumps({"now": int(now * 1000), "state": self.state, "event": event})
        self.process.stdin.write(line + "\n")
        self.process.stdin.flush()
        self.state = json.loads(self.process.stdout.readline())["state"]
    def place(self, now, waiting, running, runs):
        asks = [{"job": j["id"], "who": j["who"], "only": None, "failures": [], "erred": [],
                 "submitted": int(j["at"] * 1000),
                 "runs": [[m, sorted(int(s * 1000) for s in runs[j["command"], m])]
                          for m in self.cores_of if (j["command"], m) in runs]} for j in waiting]
        going = [{"job": n, "who": j["who"], "placed": int(began * 1000),
                  "runs": sorted(int(s * 1000) for s in runs.get((j["command"], m), []))}
                 for n, (j, m, began) in running.items()]
        self.tell(now, {"type": "fill", "facts": {
            "asks": asks, "going": going, "trouble": [],
            "seen": [{"node": n, "quiet": 0, "busy": 0, "ram": None, "disk": None} for n in self.cores_of],
            "step": SETTINGS["equal_load_or_speed_within_percent"],
            "patience": SETTINGS["keep_machine_clear_after_minutes"] * 60000,
            "drained": [], "leastDisk": 0, "pause": 0, "tooMany": 1, "mostLost": 1,
            "rest": 0}})
        return {a["spec"]["id"]: a["parts"][0]["node"] for a in self.state["alloc"]}

class Fastest:
    def __init__(self, cores_of, speed):
        self.cores_of, self.speed = cores_of, speed
    def tell(self, now, event):
        pass
    def stop(self):
        pass
    def place(self, now, waiting, running, runs):
        free = {m: c - sum(j["cores"] for j, on, _ in running.values() if on == m)
                for m, c in self.cores_of.items()}
        chosen = {}
        for job in waiting:
            able = [m for m in free if free[m] >= job["cores"]]
            if able:
                machine = chosen[job["id"]] = max(able, key=self.speed.get)
                free[machine] -= job["cores"]
        return chosen

def simulate(policy, jobs, known={}):
    waiting, running, runs, ends, took, now = [], {}, dict(known), [], [], 0
    coming = list(reversed(jobs))
    while coming or ends:
        if ends and (not coming or ends[0][0] <= coming[-1]["at"]):
            now, n, seconds = heapq.heappop(ends)
            job, machine, _ = running.pop(n)
            key = job["command"], machine
            runs[key] = (runs.get(key, []) + [seconds])[-SETTINGS["learn_from_runs"]:]
            took.append(now - job["at"])
            policy.tell(now, {"type": "complete", "job": n, "attempt": 0})
        else:
            job = coming.pop()
            now = job["at"]
            waiting.append(job)
            policy.tell(now, {"type": "submit", "job": job["id"], "wish": {
                "given": {"cores": job["cores"], "ram_mb": 1}, "least": NOTHING, "learned": NOTHING,
                "each": {**NOTHING, "local": 1}, "only": None}, "named": None})
        chosen = policy.place(now, waiting, running, runs)
        for job in [j for j in waiting if j["id"] in chosen]:
            waiting.remove(job)
            running[job["id"]] = job, chosen[job["id"]], now
            seconds = job["seconds"][chosen[job["id"]]]
            heapq.heappush(ends, (now + seconds, job["id"], seconds))
    assert len(took) == len(jobs)
    policy.stop()
    return mean(took), sorted(took)[int(0.95 * len(took))], now

def score(task):
    (cores, slower, load, spread), seed = task
    cores_of = dict(enumerate(cores, 1))
    jobs = make_jobs(seed, cores_of, load, slower, spread)
    return [simulate(policy(cores_of, {1: 1000, 2: int(1000 / slower)}), jobs) for policy in (Fastest, Kernel)]

def batch(task):
    (size, error), seed = task
    r = random.Random(seed)
    slower = {n: r.choice([1, 1.3, 2, 4]) for n in range(1, r.randint(2, 4) + 1)}
    spread = r.choice([0.5, 1, 1.5])
    usual = {n: 120 * r.lognormvariate(0, spread) for n in range(1, size + 1)}
    true = {n: s * r.lognormvariate(0, error) for n, s in usual.items()}
    jobs = [{"id": n, "at": 0, "command": n, "cores": 1, "who": 0, "seconds": {m: s * times for m, times in slower.items()}}
            for n, s in true.items()]
    known = {(n, m): [s * times] for n, s in usual.items() for m, times in slower.items()}
    least = max(sum(true.values()) / sum(1 / t for t in slower.values()), max(true.values()) * min(slower.values()))
    ran = [simulate(policy(dict.fromkeys(slower, 1), {n: int(1000 / t) for n, t in slower.items()}), jobs, known) for policy in (Fastest, Kernel)]
    return [(took / ran[0][0], end / least) for took, _, end in ran]

if __name__ == "__main__":
    cases = [(c, s, l, 0.3) for c in ((16, 8), (8, 16)) for s in (1.3, 2, 4) for l in (0.3, 0.85)]
    with Pool(max(1, os.cpu_count() - 1)) as pool:
        scores = pool.map_async(score, [(c, seed) for c in cases for seed in range(SEEDS)], chunksize=1)
        kinds = [(size, error) for size in (5, 15, 40) for error in (0.1, 0.5)]
        batches = pool.map(batch, [(k, seed) for k in kinds for seed in range(SEEDS)], chunksize=1)
        scores = scores.get()
    for n, (cores, slower, load, spread) in enumerate(cases):
        mine = scores[n * SEEDS:(n + 1) * SEEDS]
        means = [[mean(one[p][i] for one in mine) for i in (0, 1)] for p in range(len(POLICIES))]
        print(f"{cores[0]} cores and {cores[1]} {slower}x slower, {load:.0%} busy: "
              + ", ".join(f"{name} {m:.0f}/{m95:.0f}" for name, (m, m95) in zip(POLICIES, means)))
    together = mean(ours[0] / simple[0] for simple, ours in scores)
    print(f"all streams: kernel mean {together:.2f} of the fastest machine's" + (" TOO SLOW" if together > 1 else ""))
    failed = together > 1
    for n, (size, error) in enumerate(kinds):
        mine = batches[n * SEEDS:(n + 1) * SEEDS]
        took, ends = ([mean(one[p][i] for one in mine) for p in range(len(POLICIES))] for i in (0, 1))
        bad = took[1] > took[0] or ends[1] > ends[0]
        failed |= bad
        print(f"{size} at once, times known to {error:.0%}: ends over the least possible "
              + ", ".join(f"{name} {e:.3f}" for name, e in zip(POLICIES, ends))
              + f"; kernel mean {took[1]:.2f} of the fastest machine's" + (" TOO SLOW" if bad else ""))
    sys.exit(failed)
