"""No daemon, account changes or network. Use real admission and attempt transitions."""

from concurrent.futures import Future
from dataclasses import asdict, replace
from io import BytesIO
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Barrier, Lock
import unittest
from unittest.mock import patch

import fleet, worker, scheduler
from capacity import _on_ac, Capacity, GiB
from fleet import Endpoint, Lost, PACKAGE

IDLE = Capacity(4, 0, 16 * GiB, 32 * GiB, 256 * GiB, True)


def node(name, *deps):
    return dict(id=name, deps=list(deps), root="/unused", target=name,
                platform="p", toolchain="lean")


class Snapshot:
    """Only the test holds bytes in memory. A owns the actual shared store."""
    def __init__(self):
        self.staged = {}
        self.installed = {}

    def generation(self):
        return self

    def identity(self, pin):
        return "p", "lean"

    def inputs(self, root):
        return dict(descriptor=dict(module=Path(root).name, options=[], facet="leanArts",
                                    toolchain="lean", platform="p"))

    def fetch(self, root, key, inputs):
        if inputs["descriptor"]["module"] != key:
            raise ValueError(inputs)
        (root / "lean-toolchain").write_text("pin")
        (root / (key + ".in")).write_text(key)
        return root

    def stage(self, root, descriptor):
        key = descriptor["module"]
        attempt = root.parent.name + key
        self.staged[attempt] = (root / (key + ".out")).read_bytes()
        return attempt

    def install(self, root, outputs):
        self.installed[Path(root).name] = self.staged[outputs]


def compile_fixture(root, targets, options):
    key = targets[0][1:].split(":")[0]
    (root / (key + ".out")).write_bytes((root / (key + ".in")).read_bytes())


class FixtureLake:
    compile = staticmethod(compile_fixture)

    def __init__(self, root, options, slots):
        self.root = root
        self.options = options
        self.ready = Future()
        self.ready.set_result(None)

    def submit(self, targets):
        type(self).compile(self.root, targets, self.options)
        done = Future()
        done.set_result(None)
        return done

    def close(self):
        pass


class Protocol(unittest.TestCase):
    def test_delayed_attempt(self):
        late = subprocess.CompletedProcess([], 0, stdout='{"attempt":"revoked"}')
        with patch.object(fleet.subprocess, "run", return_value=late):
            with self.assertRaisesRegex(RuntimeError, "mismatched"):
                Endpoint("a", "a", "/worker", True).request({"attempt": "current"}, 5)

    def test_record_boundaries(self):
        stream = BytesIO()
        worker._write(stream, {"attempt": "one"})
        stream.seek(0)
        self.assertEqual(worker._read(stream), {"attempt": "one"})
        with self.assertRaises(ValueError):
            worker._read(BytesIO(stream.getvalue()[:-1]))
        with patch.object(worker, "LIMIT", 5), self.assertRaises(ValueError):
            worker._read(BytesIO(stream.getvalue()))

    def test_unknown_remote_outcome(self):
        remote = Endpoint("a", "10.0.0.1", "/worker", False)
        disconnected = subprocess.CalledProcessError(255, "mosshi-run")
        answer = subprocess.CompletedProcess([], 0, stdout="a")
        with patch.object(fleet.subprocess, "run", side_effect=[disconnected, answer]) as run:
            with self.assertRaises(Lost):
                remote.request({"attempt": "test"}, 30)
            self.assertEqual(run.call_count, 2)
            self.assertEqual(run.call_args_list[0].args[0][1:],
                             ["10.0.0.1", "-t", "30", "--pipe", "--", "/worker rpc"])
            self.assertEqual(run.call_args_list[1].args[0][1:],
                             ["10.0.0.1", "-t", "15", "--", "hostname"])

    def test_capacity(self):
        self.assertEqual(replace(IDLE, load=0.01, cpus=1).slots(GiB), 1)
        for bad in [dict(load=float("nan")), dict(cpus=0), dict(load=-1)]:
            self.assertEqual(replace(IDLE, **bad).slots(GiB), 0)
        self.assertEqual(IDLE.slots(40 * GiB), 0)


class Tests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.snapshot = Snapshot()
        self.workers = {}
        self.calls = []
        self.gates = {}
        self.simulate = None
        self.lock = Lock()
        self.add_worker("a")
        for p in (patch.object(fleet, "inputs", return_value=self.snapshot),
                  patch.object(fleet, "discover", self.discover),
                  patch.object(Endpoint, "request", lambda ep, m, t: self.route(ep, m, t)),
                  patch.object(worker, "Lake", FixtureLake),
                  patch.object(worker, "sample", return_value=IDLE)):
            p.start()
            self.addCleanup(p.stop)

    def add_worker(self, name, capacity=IDLE):
        self.workers[name] = worker.Service(self.base, self.snapshot)
        self.gates[name] = capacity

    def discover(self):
        return [Endpoint(n, n, "/unused", False) for n in self.workers]

    def route(self, endpoint, message, seconds):
        service = self.workers[endpoint.name]
        if message["op"] == "close":
            return service.handle(message)
        if message["op"] == "probe":
            return dict(service.handle(message), capacity=asdict(self.gates[endpoint.name]))
        with self.lock:
            self.calls.append((endpoint.name, message["key"]))
        result = service.handle(message)
        if self.simulate:
            self.simulate(endpoint, result)
        return result

    def execute(self, action, slot):
        action.update(key=action["id"], scratch=GiB, descriptor=dict(module=action["id"], deps=[]))
        root = self.base / "source" / action["id"]
        root.mkdir(parents=True, exist_ok=True)
        (root / "lean-toolchain").write_text("pin")
        slot.build(root, ["+" + action["target"] + ":leanArts"], [])

    def test_one_process_per_generation(self):
        with patch.object(worker, "Lake", wraps=FixtureLake) as starts:
            for i in (1, 2):
                scheduler.run([node("x"), node("y", "x")], self.execute)
                self.assertEqual(starts.call_count, i)
                self.assertEqual(self.workers["a"].sessions, {})
                self.assertEqual(list(self.base.iterdir()), [self.base / "source"])

    def test_lost_worker_stays_retired(self):
        self.add_worker("b", replace(IDLE, load=1))
        def lose(endpoint, result):
            if endpoint.name == "a":
                raise Lost("disconnected")
        self.simulate = lose
        scheduler.run([node("x"), node("y", "x")], self.execute)
        self.assertEqual(self.calls, [("a", "x"), ("b", "x"), ("b", "y")])
        self.assertTrue(all(not service.sessions for service in self.workers.values()))

    def test_validation_first(self):
        for actions in ([node("a"), node("a")], [node("a", "b")], [node("a", "a")]):
            with self.assertRaises(ValueError):
                scheduler.run(actions, self.execute)
        self.assertEqual(self.calls, [])

    def test_hit_without_discovery(self):
        with patch.object(fleet, "discover", side_effect=AssertionError):
            scheduler.run([node("a")], lambda a, w: None)

    def test_parallel_diamond(self):
        self.add_worker("b")
        barrier = Barrier(2, timeout=5)
        def barrier_at_fork(root, targets, options):
            if targets[0] in ("+b:leanArts", "+c:leanArts"):
                self.assertIn("a", self.snapshot.installed)
                barrier.wait()
            if targets == ["+d:leanArts"]:
                self.assertEqual(set(self.snapshot.installed), set("abc"))
            compile_fixture(root, targets, options)
        with patch.object(FixtureLake, "compile", barrier_at_fork):
            scheduler.run([node("a"), node("b", "a"), node("c", "a"), node("d", "b", "c")],
                          self.execute)
        self.assertEqual(set(n for n, k in self.calls if k in "bc"), {"a", "b"})
        self.assertEqual(self.snapshot.installed, {k: k.encode() for k in "abcd"})

    def test_single_slot_queue(self):
        self.gates["a"] = replace(IDLE, cpus=1)
        nodes = [node(str(n)) for n in range(70)]
        scheduler.run(nodes, self.execute)
        self.assertCountEqual(self.calls, [("a", str(n)) for n in range(70)])
        self.assertEqual(len(self.snapshot.installed), 70)

    def test_cost_counts_only_missing_keys(self):
        stats = fleet.Costs()
        for elapsed in (19, 18):
            stats.observe(elapsed, dict(fetch=1, startup=10, ready_wait=0, compile=4, stage=1))
        deps = [("X", "x", "d"), ("Y", "y", "e")]
        self.assertEqual(stats.estimate(deps, {"x"}, 2), (2, 2))
        self.assertEqual(stats.estimate(deps, {"x", "y"}, 2), (0, 2))

    def test_busy_producer_or_idle_consumer(self):
        pool = scheduler.Pool()
        action = dict(id="job", key="key", priority=(0, 0))
        producer = fleet.Offer(Endpoint("a", "a", "", True), IDLE, 1, 0, 2)
        consumer = fleet.Offer(Endpoint("b", "b", "", False), IDLE, 1, 3, 2)
        pool.used["a"] = 1
        with patch.object(pool.fleet, "offers", return_value=[producer, consumer]), \
                patch.object(pool.lock, "wait", side_effect=lambda: pool.release("a")) as blocked:
            self.assertEqual(pool.acquire(action).name, "a")
            blocked.assert_called_once()
        with patch.object(pool.fleet, "offers", return_value=[producer, replace(consumer, transfer=1)]):
            self.assertEqual(pool.acquire(action).name, "b")

    def test_load_before_affinity(self):
        self.add_worker("b")
        self.gates["a"] = replace(IDLE, load=1)
        scheduler.run([node("a")], self.execute)
        self.assertEqual(self.calls, [("b", "a")])

    def test_capacity_rechecked_before_fetch(self):
        with patch.object(worker, "sample", side_effect=[IDLE, replace(IDLE, ac=False)]):
            with self.assertRaisesRegex(RuntimeError, "capacity changed"):
                scheduler.run([node("a")], self.execute)
        self.assertFalse(self.snapshot.staged)
        self.assertEqual(self.workers["a"].active, 0)

    def test_lost_after_upload(self):
        self.add_worker("b", replace(IDLE, load=1))
        def lose(endpoint, result):
            if endpoint.name == "a":
                raise Lost("detached")
        self.simulate = lose
        scheduler.run([node("a")], self.execute)
        self.assertEqual(self.calls, [("a", "a"), ("b", "a")])
        self.assertEqual(len(self.snapshot.staged), 2)
        self.assertEqual(self.snapshot.installed, {"a": b"a"})

    def test_exhausted(self):
        def disconnect(endpoint, result):
            raise Lost("lost")
        self.simulate = disconnect
        with self.assertRaisesRegex(RuntimeError, "no eligible"):
            scheduler.run([node("a"), node("b", "a")], self.execute)
        self.assertEqual(self.calls, [("a", "a")])
        self.assertFalse(self.snapshot.installed)

    def test_wrong_action(self):
        self.simulate = lambda ep, reply: reply.update(key="other")
        with self.assertRaisesRegex(RuntimeError, "wrong action"):
            scheduler.run([node("a")], self.execute)
        self.assertFalse(self.snapshot.installed)

    def test_failed_build(self):
        self.add_worker("b")
        def fail(root, targets, options):
            (root / "out").write_text("partial")
            raise RuntimeError("failed")
        with patch.object(FixtureLake, "compile", fail), self.assertRaisesRegex(RuntimeError, "failed"):
            scheduler.run([node("a"), node("b", "a")], self.execute)
        self.assertEqual(len(self.calls), 1)
        self.assertEqual(list(self.base.iterdir()), [self.base / "source"])
        self.assertFalse(self.snapshot.staged)
        self.assertFalse(self.snapshot.installed)

    def test_admission(self):
        for bad in (dict(ac=False), dict(load=4), dict(memory=GiB), dict(free=8 * GiB)):
            self.gates["a"] = replace(IDLE, **bad)
            with self.assertRaisesRegex(RuntimeError, "no eligible"):
                scheduler.run([node("a")], self.execute)
        self.gates["a"] = IDLE
        for field in ("platform", "toolchain"):
            with self.assertRaisesRegex(RuntimeError, "no eligible"):
                scheduler.run([dict(node("a"), **{field: "other"})], self.execute)
        self.assertFalse(self.calls)

    def test_ac_supply(self):
        for name, kind in (("BAT1", "Battery"), ("ACAD", "Mains")):
            (self.base / name).mkdir()
            (self.base / name / "type").write_text(kind)
        (self.base / "BAT1/status").write_text("Not charging")
        self.assertFalse(_on_ac(self.base))
        (self.base / "ACAD/online").write_text("1")
        self.assertTrue(_on_ac(self.base))

    def test_dango(self):
        device = dict(name="a", state="active", platform="p", addr="10.0.0.1")
        target = dict(pkg=PACKAGE, path="/worker", service="user:worker", manage=True, device="a")
        seen = dict(pkg=PACKAGE, path="/worker", sha="sha", healthy=True, serviceUp=True,
                    staleProcess=False)
        report = dict(device="a", age=2, seen=[seen])
        package = dict(name=PACKAGE, artifacts=[dict(sha="sha", platform="p")])
        status = dict(manifest=dict(devices=[device], targets=[target], packages=[package]),
                      reports=[report])
        self.assertEqual(list(fleet.endpoints(status, "a")), [Endpoint("a", "10.0.0.1", "/worker", True)])
        for obj, field, value in ((report, "age", 999), (target, "manage", False),
                                  (seen, "healthy", False), (seen, "sha", "old"),
                                  (seen, "staleProcess", True), (device, "state", "draining")):
            with patch.dict(obj, {field: value}):
                self.assertEqual(list(fleet.endpoints(status, "other")), [])
