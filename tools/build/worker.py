"""Dango worker. The only routable interface is the user's Mosshi account.
The worker can upload a private result. Only the coordinator can publish it.
"""

from contextlib import contextmanager
from dataclasses import asdict
import fcntl
import json
import os
from pathlib import Path
import signal
import socket
from socketserver import StreamRequestHandler, ThreadingUnixStreamServer
import subprocess
import sys
import tempfile
from threading import Lock
from time import monotonic

from capacity import GiB, sample
from fleet import BUILD_SECONDS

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


def lake(root, targets, options):
    """All workers execute the same pinned toolchain inside a private snapshot."""
    import driver
    deadline = monotonic() + BUILD_SECONDS - 15
    with tempfile.TemporaryFile(dir=root.parent) as log:
        env = dict(driver.lake_env(root), LEAN_NUM_THREADS="1")
        with subprocess.Popen(["lake", "--rehash", *driver.lake_args(root), *options, "build", *targets], cwd=root, env=env,
                              start_new_session=True, stdin=subprocess.DEVNULL,
                              stdout=log, stderr=subprocess.STDOUT) as proc:
            try:
                while True:
                    try:
                        status = proc.wait(timeout=5)
                        break
                    except subprocess.TimeoutExpired:
                        if monotonic() >= deadline:
                            raise TimeoutError("Lake deadline exceeded")
                        live = sample(root)
                        if not live.ac or live.free < max(8 * GiB, live.total // 20):
                            raise RuntimeError("worker lost external power or disk headroom")
            finally:
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGKILL)
            if status:
                log.seek(max(0, log.tell() - 8192))
                raise RuntimeError(f"Lake exit {status}: {log.read().decode(errors='replace')}")


class Service:
    def __init__(self, directory, snapshot):
        self.directory = Path(directory).resolve()
        self.snapshot = snapshot
        self.lock = Lock()
        self.active = 0
        self.reserved = 0

    @contextmanager
    def admit(self, size):
        if type(size) is not int or size < 0:
            raise ValueError("invalid scratch size")
        with self.lock:
            now = sample(self.directory)
            size = max(size, GiB)
            if (now.slots(size) <= self.active or
                    now.free - self.reserved - size < max(8 * GiB, now.total // 20)):
                raise RuntimeError("worker capacity changed")
            self.active += 1
            self.reserved += size
        try:
            yield
        finally:
            with self.lock:
                self.active -= 1
                self.reserved -= size

    def handle(self, request):
        attempt = request["attempt"]
        if request["op"] == "probe":
            platform, toolchain = self.snapshot.identity(request["pin"])
            return dict(attempt=attempt, platform=platform, toolchain=toolchain,
                        capacity=asdict(sample(self.directory)))
        if request["op"] != "build":
            raise ValueError("unsupported worker request")
        start = monotonic()
        key = request["key"]
        with self.admit(request["scratch"]), tempfile.TemporaryDirectory(dir=self.directory) as tmp:
            root = Path(tmp) / "project"
            root.mkdir()
            descriptor = request["inputs"]["descriptor"]
            platform, toolchain = self.snapshot.identity(request["pin"])
            if ((request["platform"], request["toolchain"]) != (platform, toolchain) or
                    (descriptor["platform"], descriptor["toolchain"]) != (platform, toolchain)):
                raise ValueError("descriptor does not match worker")
            root = self.snapshot.fetch(root, key, request["inputs"])
            if (root / "lean-toolchain").read_text() != request["pin"]:
                raise ValueError("snapshot pin does not match worker")
            facet = descriptor["facet"]
            if (facet not in ("leanArts", "o") or request["options"] != descriptor["options"] or
                    request["targets"] != ["+" + descriptor["module"] + ":" + facet]):
                raise ValueError("wrong module or Lake options")
            fetched = monotonic()
            lake(root, request["targets"], request["options"])
            compiled = monotonic()
            outputs = self.snapshot.stage(root, descriptor)
            timing = dict(fetch=fetched-start, compile=compiled-fetched, stage=monotonic()-compiled)
            return dict(attempt=attempt, key=key, outputs=outputs, timing=timing)


class WorkerServer(ThreadingUnixStreamServer):
    request_queue_size = 128


def serve(service):
    class Handler(StreamRequestHandler):
        def handle(self):
            self.connection.settimeout(BUILD_SECONDS)
            request = _read(self.rfile)
            try:
                result = service.handle(request)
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
        with WorkerServer(str(SOCKET), Handler) as server:
            try:
                server.serve_forever()
            finally:
                SOCKET.unlink(missing_ok=True)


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
