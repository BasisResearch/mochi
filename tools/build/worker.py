"""Dango worker. The only routable interface is the user's Mosshi account.
The worker can upload a private result. Only the coordinator can publish it.
"""

from contextlib import contextmanager
from dataclasses import asdict
import fcntl
import json
import os
from pathlib import Path
from uuid import uuid4
import socket
from socketserver import StreamRequestHandler, ThreadingUnixStreamServer
from lake_session import Lake
import sys
import tempfile
from threading import Lock
from time import monotonic

from capacity import GiB, sample
from fleet import BUILD_SECONDS, Lost

SOCKET = Path.home() / ".local/share/mochi/build.sock"
LIMIT = 128 << 20  # One bounded module transfer per connection.


def _read(stream):
    data = stream.readline(LIMIT + 1)
    if len(data) > LIMIT or not data.endswith(b"\n"):
        raise ValueError("oversized or incomplete worker message")
    return json.loads(data)


def _write(stream, value):
    data = json.dumps(value).encode() + b"\n"
    if len(data) > LIMIT:
        raise ValueError("oversized worker message")
    stream.write(data)
    stream.flush()


class Generation:
    """One immutable tree. Stage files under the lock, wait for Lake outside it."""
    def __init__(self, directory, snapshot):
        self.snapshot = snapshot.generation()
        self.tmp = tempfile.TemporaryDirectory(dir=directory)
        self.tree = Path(self.tmp.name) / "project"
        self.tree.mkdir()
        self.lock = Lock()
        self.lake = None
        self.active = 0
        self.touched = monotonic()
        self.claimed = set()
        self.lost = False

    def close(self):
        try:
            if self.lake:
                return self.lake.close()
        finally:
            self.tmp.cleanup()

    def wait(self, future, deadline):
        while monotonic() < deadline:
            try:
                return future.result(timeout=5)
            except TimeoutError:
                live = sample(self.tree)
                if not live.ac or live.free < max(8 * GiB, live.total // 20):
                    raise Lost("worker lost external power or disk headroom")
        raise Lost("Lake deadline exceeded")

    def build(self, request, slots):
        start = monotonic()
        deadline = start + BUILD_SECONDS - 15
        key = request["key"]
        descriptor = request["inputs"]["descriptor"]
        facet = descriptor["facet"]
        module = descriptor["module"]
        if (facet not in ("leanArts", "o") or request["options"] != descriptor["options"] or
                request["targets"] != ["+" + module + ":" + facet]):
            raise ValueError("wrong module or Lake options")
        with self.lock:
            if self.lost:
                raise Lost("retired generation")
            if module in self.claimed:
                raise ValueError("duplicate module in generation")
            self.claimed.add(module)
            if self.lake is None:
                self.identity = self.snapshot.identity(request["pin"])
            if ((request["platform"], request["toolchain"]) != self.identity or
                    (descriptor["platform"], descriptor["toolchain"]) != self.identity):
                raise ValueError("descriptor does not match worker")
            root = self.snapshot.fetch(self.tree, key, request["inputs"])
            if (root / "lean-toolchain").read_text() != request["pin"]:
                raise ValueError("snapshot pin does not match worker")
            fetched = monotonic()
            first = self.lake is None
            if first:
                self.lake = Lake(root, request["options"], slots)
        try:
            self.wait(self.lake.ready, deadline)
            ready = monotonic()
            self.wait(self.lake.submit(request["targets"]), deadline)
            compiled = monotonic()
            with self.lock:
                if self.lost:
                    raise Lost("retired generation")
                outputs = self.snapshot.stage(root, descriptor)
        except Lost:
            with self.lock:
                self.lost = True
                self.lake.abort()
            raise
        timing = dict(fetch=fetched-start, startup=ready-fetched if first else 0,
                      ready_wait=0 if first else ready-fetched, compile=compiled-ready,
                      stage=monotonic()-compiled)
        return dict(attempt=request["attempt"], key=key, outputs=outputs, timing=timing)


class Service:
    def __init__(self, directory, snapshot):
        self.directory = Path(directory).resolve()
        self.snapshot = snapshot
        self.lock = Lock()
        self.active = 0
        self.reserved = 0
        self.sessions = {}
        self.incarnation = uuid4().hex

    @contextmanager
    def admit(self, request):
        size = request["scratch"]
        name = request["generation"]
        if type(size) is not int or size < 0:
            raise ValueError("invalid scratch size")
        with self.lock:
            if request["incarnation"] != self.incarnation:
                raise Lost("worker restarted")
            now = sample(self.directory)
            size = max(size, GiB)
            slots = now.slots(size)
            if (slots <= self.active or
                    now.free - self.reserved - size < max(8 * GiB, now.total // 20)):
                raise RuntimeError("worker capacity changed")
            if name not in self.sessions:
                self.sessions[name] = Generation(self.directory, self.snapshot)
            session = self.sessions[name]
            session.active += 1
            self.active += 1
            self.reserved += size
        try:
            yield session, slots
        finally:
            with self.lock:
                session.active -= 1
                session.touched = monotonic()
                self.active -= 1
                self.reserved -= size

    def reap(self, name=None, shutdown=False):
        with self.lock:
            cutoff = monotonic() - BUILD_SECONDS
            expired = [k for k, s in self.sessions.items()
                       if not s.active and (shutdown or k == name or s.touched < cutoff)]
            sessions = [self.sessions.pop(k) for k in expired]
        return [log for session in sessions if (log := session.close())]

    def handle(self, request):
        attempt = request["attempt"]
        if request["op"] == "probe":
            platform, toolchain = self.snapshot.identity(request["pin"])
            return dict(attempt=attempt, platform=platform, toolchain=toolchain,
                        incarnation=self.incarnation, capacity=asdict(sample(self.directory)))
        if request["op"] == "close":
            logs = self.reap(request["generation"])
            return dict(attempt=attempt, diagnostics=logs)
        if request["op"] != "build":
            raise ValueError("unsupported worker request")
        with self.admit(request) as (session, slots):
            return session.build(request, slots)


class WorkerServer(ThreadingUnixStreamServer):
    request_queue_size = 128


def serve(service):
    class Server(WorkerServer):
        def service_actions(self):
            service.reap()

    class Handler(StreamRequestHandler):
        def handle(self):
            self.connection.settimeout(BUILD_SECONDS)
            request = _read(self.rfile)
            try:
                result = service.handle(request)
            except Lost as exc:
                result = dict(attempt=request["attempt"], lost=str(exc))
            except Exception as exc:
                result = dict(attempt=request["attempt"], error=str(exc))
            _write(self.wfile, result)

    SOCKET.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
    if os.getuid() == 0 or SOCKET.parent.stat().st_uid != os.getuid():
        raise PermissionError("requires the worker account")
    os.umask(0o077)
    with SOCKET.with_suffix(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        SOCKET.unlink(missing_ok=True)
        with Server(str(SOCKET), Handler) as server:
            try:
                server.serve_forever()
            finally:
                SOCKET.unlink(missing_ok=True)
        service.reap(shutdown=True)


def rpc():
    with socket.socket(socket.AF_UNIX) as sock:
        sock.settimeout(BUILD_SECONDS)
        sock.connect(str(SOCKET))
        with sock.makefile("rwb") as stream:
            _write(stream, json.load(sys.stdin))
            _write(sys.stdout.buffer, _read(stream))


def main():
    if sys.argv[1:] == ["version"]:
        print("mochi-build-worker 1")
    elif sys.argv[1:] == ["rpc"]:
        rpc()
    elif sys.argv[1:] == ["serve"]:
        from store import Layer, Store
        from transfer import Workspace
        profile = json.loads(Path(os.environ["MOCHI_BUILD_PROFILE"]).read_text())
        directory = Path(profile["scratch"]).resolve()
        directory.mkdir(parents=True, exist_ok=True)
        store = Store(profile["url"], Path(profile["token"]).read_text().strip(),
                      Layer(profile["cache"], profile["budget"]))
        serve(Service(directory, Workspace(store, directory)))
    else:
        raise SystemExit("usage: mochi-build-worker version | serve | rpc")


if __name__ == "__main__":
    main()
