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
        if "error" in result:
            raise RuntimeError(f"{self.name}: {result['error']}")
        return result


@dataclass(frozen=True)
class Offer:
    endpoint: Endpoint
    capacity: Capacity
    slots: int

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


class Fleet:
    def __init__(self):
        from transfer import Memo
        self.cached = {}
        self.sources = Memo(32 << 20)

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
                return endpoint, Capacity(**result["capacity"])

            with ThreadPoolExecutor(max_workers=8) as threads:
                samples = list(filter(None, threads.map(probe, discover())))
            self.cached[identity] = (time.monotonic() + REPORT_TTL, samples)
        for endpoint, capacity in self.cached[identity][1]:
            yield Offer(endpoint, capacity, capacity.slots(action["scratch"]))

    def build(self, worker, action, root, targets, options):
        start = time.monotonic()
        snapshot = inputs(action, self.sources)
        attempt = uuid4().hex
        request = dict(op="build", attempt=attempt, targets=targets, options=options,
                       key=action["key"], pin=action["pin"], platform=action["platform"],
                       toolchain=action["toolchain"], scratch=action["scratch"],
                       inputs=snapshot.inputs(root))
        sent = time.monotonic()
        result = worker.endpoint.request(request, BUILD_SECONDS)
        received = time.monotonic()
        if result.get("key") != action["key"]:
            raise RuntimeError("worker returned the wrong action")
        snapshot.install(root, result["outputs"])
        # Subtract durations, never clock readings from different hosts.
        timing = result["timing"]
        action["worker"].update(device=worker.name, slots=worker.slots, pack=sent-start,
                                rpc=received-sent, install=time.monotonic()-received, **timing)
