"""Schedule Lake actions. Only execute may publish. A hit never asks for a slot."""

from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from heapq import heappop, heappush
from pathlib import Path
from threading import Condition
from time import monotonic

from capacity import GiB
from fleet import Fleet, Lost


class Pool:
    def __init__(self):
        self.fleet = Fleet()
        self.lock = Condition()
        self.used = Counter()
        self.stopped = False
        self.waiters = {}

    def stop(self):
        with self.lock:
            self.stopped = True
            self.lock.notify_all()

    def acquire(self, action):
        # A burst of leaf callbacks must not starve the next critical import.
        with self.lock:
            self.waiters[action["id"]] = action["priority"]
            try:
                return self.choose(action)
            finally:
                del self.waiters[action["id"]]
                self.lock.notify_all()

    def choose(self, action):
        while not self.stopped:
            if action["priority"] != min(self.waiters.values()):
                self.lock.wait()
                continue
            eligible = [w for w in self.fleet.offers(action) if w.slots > 0]
            if eligible:
                def rank(w):
                    # Compare fetching missing imports with waiting for a producer.
                    # A full slot always loses a tie. Only active work can delay us.
                    busy = self.used[w.name] >= w.slots
                    cost = w.transfer + (w.wait if busy else 0)
                    load = (w.capacity.load + self.used[w.name]) / w.capacity.cpus
                    affinity = sha256((action["key"] + "\0" + w.name).encode()).digest()
                    return cost, busy, load, affinity

                chosen = min(eligible, key=rank)
                if self.used[chosen.name] < chosen.slots:
                    self.used[chosen.name] += 1
                    return chosen
            if not any(self.used.values()):
                raise RuntimeError(f"{action['id']}: no eligible build worker")
            self.lock.wait()
        raise RuntimeError("build stopped")

    def release(self, name):
        with self.lock:
            self.used[name] -= 1
            self.lock.notify_all()


class Worker:
    def __init__(self, pool, action):
        self.pool = pool
        self.action = action
        self.action["worker"] = dict(queue=monotonic() - action.pop("ready"))

    def build(self, root, targets, options):
        """One callback, at most one private attempt per device on loss."""
        descriptor = self.action.get("descriptor")
        if not descriptor or "key" not in self.action:
            raise ValueError("missing module descriptor or action key")
        self.action["pin"] = (Path(root) / "lean-toolchain").read_text()
        self.action.setdefault("scratch", 2 * GiB)
        loss = None
        while True:
            try:
                start = monotonic()
                worker = self.pool.acquire(self.action)
                self.action["worker"]["queue"] += monotonic() - start
            except RuntimeError as exc:
                raise exc from loss
            try:
                return self.pool.fleet.build(worker, self.action, root, targets, options)
            except Lost as exc:
                loss = exc
                # Only lost private attempts may be reassigned. Build errors propagate.
                self.pool.fleet.retire(worker.name)
            finally:
                self.pool.release(worker.name)


def run(actions, execute):
    """Validate the entire graph before starting any callbacks."""
    graph = TopologicalSorter()
    by_id = {}
    for action in actions:
        key = action["id"]
        if key in by_id:
            raise ValueError(f"duplicate action {key}")
        for dep in action["deps"]:
            if dep not in by_id:
                raise ValueError(f"{key}: missing or out-of-order dependency {dep}")
        by_id[key] = action
        graph.add(key, *action["deps"])
    graph.prepare()
    pool = Pool()
    # The graph is topologically ordered. Its reverse gives the longest
    # downstream path in one pass, even when deps is the transitive closure.
    depth = Counter()
    for action in reversed(actions):
        for dep in action["deps"]:
            depth[dep] = max(depth[dep], depth[action["id"]] + 1)
    for index, action in enumerate(actions):
        action["priority"] = (-depth[action["id"]], index)
    ready = []
    running = {}
    # Bound outstanding store callbacks even on a graph with thousands of leaves.
    limit = 32
    with pool.fleet, ThreadPoolExecutor(max_workers=limit) as executor:
        try:
            while graph.is_active():
                for key in graph.get_ready():
                    by_id[key]["ready"] = monotonic()
                    heappush(ready, (by_id[key]["priority"], key))
                while ready and len(running) < limit:
                    _, key = heappop(ready)
                    action = by_id[key]
                    job = executor.submit(execute, action, Worker(pool, action))
                    running[job] = key
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for job in finished:
                    job.result()
                    graph.done(running.pop(job))
        finally:
            pool.stop()
            for job in running:
                job.cancel()
