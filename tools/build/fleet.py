"""Discover live Dango targets. Mosshi carries requests to a fixed worker entry point."""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import json
import logging
import os
from pathlib import Path
import shlex
import subprocess
import time
from threading import Lock
from uuid import uuid4

from capacity import Capacity

PACKAGE = "mochi-build-worker"
PROBE_SECONDS = 10
REPORT_TTL = 10
BUILD_SECONDS = 1800


class Lost(RuntimeError):
    """No result was accepted. A private attempt may still be running."""


@dataclass(frozen=True)
class Endpoint:
    name: str
    host: str
    path: str
    local: bool

    def request(self, message, seconds):
        cmd = [self.path, "rpc"]
        if not self.local:
            cmd = [str(Path.home() / ".local/bin/mosshi-run"), self.host,
                   "-t", str(seconds), "--pipe", "--", shlex.join(cmd)]
        try:
            reply = subprocess.run(cmd, input=json.dumps(message), text=True, capture_output=True,
                                   timeout=seconds + 5, check=True)
        except (OSError, subprocess.SubprocessError) as exc:
            if not self.local and (isinstance(exc, subprocess.TimeoutExpired)
                                   or getattr(exc, "returncode", None) in (124, 255)):
                # A disconnected call may have run. Never replay that command.
                status = subprocess.run([cmd[0], self.host, "-t", "15", "--", "hostname"],
                                        capture_output=True, text=True, timeout=20)
                if status.returncode:
                    logging.error("Mosshi hostname probe failed on %s: %s",
                                  self.name, status.stderr.strip())
            raise Lost(f"{self.name}: {exc}") from exc
        if not reply.stdout:
            raise Lost(f"{self.name}: worker disconnected")
        result = json.loads(reply.stdout)
        if result.get("attempt") != message["attempt"]:
            raise RuntimeError(f"{self.name}: mismatched worker reply")
        if "lost" in result:
            raise Lost(result["lost"])
        if "error" in result:
            raise RuntimeError(f"{self.name}: {result['error']}")
        return result


@dataclass(frozen=True)
class Offer:
    endpoint: Endpoint
    capacity: Capacity
    slots: int
    transfer: float = 0
    wait: float = 0

    @property
    def name(self):
        return self.endpoint.name


def endpoints(status, local):
    manifest = status["manifest"]
    active = {d["name"]: d for d in manifest["devices"] if d["state"] == "active"}
    reports = {r["device"]: r for r in status["reports"]
               if isinstance(r.get("age"), int) and 0 <= r["age"] <= 90}
    hashes = {b["platform"]: b["sha"] for p in manifest["packages"] if p["name"] == PACKAGE
              for b in p["artifacts"]}
    for t in manifest["targets"]:
        name = t["device"]
        if (t["pkg"] != PACKAGE or not t["manage"] or not t["service"]
                or name not in active or name not in reports):
            continue
        device = active[name]
        sha = hashes.get(device["platform"])
        if sha and any(s["pkg"] == PACKAGE and s["path"] == t["path"] and s["sha"] == sha
                       and s["healthy"] and s["serviceUp"] and not s["staleProcess"]
                       for s in reports[name]["seen"]):
            yield Endpoint(name, device["addr"], t["path"], name == local)


def discover():
    config = Path(os.environ.get("DANGO_HOME", Path.home() / ".local/share/dango")) / "config.json"
    local = json.loads(config.read_text())["device"]
    result = subprocess.run(["dango", "status", "--json"], capture_output=True,
                            text=True, timeout=15)
    # Dango returns 1 with a valid report when another package needs attention.
    if result.returncode not in (0, 1):
        result.check_returncode()
    return list(endpoints(json.loads(result.stdout), local))


def inputs(action, sources):
    from transfer import Inputs
    return Inputs(action["descriptor"], action["store"].records, sources)


@dataclass
class Costs:
    samples: int = 0
    compile: float = 0
    link: float = 0

    def observe(self, rpc, timing):
        # The smallest observed round trip outside the worker approximates
        # the cost of moving one bundle. Do not count startup or compilation.
        wire = max(0, rpc - sum(timing[k] for k in
                               ("fetch", "startup", "ready_wait", "compile", "stage")))
        self.link = min(self.link, wire) if self.samples else wire
        self.compile += timing["compile"]
        self.samples += 1

    def estimate(self, deps, known, slots):
        if not self.samples or not slots:
            return 0, 0
        missing = sum(key not in known for _, key, _ in deps)
        return missing * self.link, self.compile / (self.samples * slots)


class Fleet:
    def __init__(self):
        from transfer import Memo
        self.sources = Memo(32 << 20)
        self.cached = {}
        self.lock = Lock()
        self.generation = uuid4().hex
        self.devices = {}
        self.known = {}
        self.costs = {}
        self.retired = set()

    def close(self):
        for name in self.known:
            endpoint, _ = self.devices[name]
            try:
                message = dict(op="close", generation=self.generation, attempt=uuid4().hex)
                reply = endpoint.request(message, 30)
                for log in reply["diagnostics"]:
                    logging.error("Lake on %s: %s", name, log)
            except (RuntimeError, ValueError) as exc:
                logging.warning("Worker will expire abandoned session: %s", exc)

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()

    def retire(self, name):
        with self.lock:
            self.retired.add(name)

    def offers(self, action):
        identity = (action["platform"], action["toolchain"])
        now = time.monotonic()
        if identity not in self.cached or now >= self.cached[identity][0]:
            def probe(endpoint):
                try:
                    result = endpoint.request(dict(op="probe", attempt=uuid4().hex, pin=action["pin"]),
                                              PROBE_SECONDS)
                except RuntimeError as exc:
                    logging.warning("Skipping unavailable build worker %s: %s", endpoint.name, exc)
                    return None
                if (result["platform"], result["toolchain"]) != identity:
                    return None
                return endpoint, Capacity(**result["capacity"]), result["incarnation"]

            with ThreadPoolExecutor(max_workers=8) as threads:
                samples = list(filter(None, threads.map(probe, discover())))
            self.cached[identity] = (time.monotonic() + REPORT_TTL, samples)
        for endpoint, capacity, incarnation in self.cached[identity][1]:
            with self.lock:
                name = endpoint.name
                if name in self.retired or self.devices.get(name, (endpoint, incarnation)) != (endpoint, incarnation):
                    continue
                self.devices[name] = endpoint, incarnation
                slots = capacity.slots(action["scratch"])
                costs = self.costs.setdefault(name, Costs())
                transfer, wait = costs.estimate(action["descriptor"]["deps"],
                                                self.known.get(name, ()), slots)
            yield Offer(endpoint, capacity, slots, transfer, wait)

    def build(self, worker, action, root, targets, options):
        start = time.monotonic()
        snapshot = inputs(action, self.sources)
        with self.lock:
            snapshot.known = frozenset(self.known.setdefault(worker.name, set()))
            incarnation = self.devices[worker.name][1]
        attempt = uuid4().hex
        request = dict(op="build", attempt=attempt, targets=targets, options=options,
                       generation=self.generation, incarnation=incarnation,
                       key=action["key"], pin=action["pin"], platform=action["platform"],
                       toolchain=action["toolchain"], scratch=action["scratch"],
                       inputs=snapshot.inputs(root))
        sent = time.monotonic()
        result = worker.endpoint.request(request, BUILD_SECONDS)
        received = time.monotonic()
        if result.get("key") != action["key"]:
            raise RuntimeError("worker returned the wrong action")
        with self.lock:
            if worker.name in self.retired:
                raise Lost("retired generation")
            self.costs[worker.name].observe(received-sent, result["timing"])
            known = self.known[worker.name]
            known.add(action["key"])
            known.update(k for _, k, _ in action["descriptor"]["deps"])
        snapshot.install(root, result["outputs"])
        # Subtract durations, never clock readings from different hosts.
        timing = result["timing"]
        action["worker"].update(device=worker.name, slots=worker.slots, pack=sent-start,
                                rpc=received-sent, install=time.monotonic()-received, **timing)
