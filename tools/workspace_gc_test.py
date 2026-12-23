"""Private regressions, including real removals in temporary directories. Run python3 tools/workspace_gc_test.py after lake build mochi."""
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import fcntl
import os
import shutil
from pathlib import Path
import subprocess
import sys
import tempfile
# tools/ is this file's own directory, so the helper imports without a path dance
sys.path.insert(0, str(Path(__file__).resolve().parent))
from search_path import path_for

import threading
import time

MOCHI = Path(__file__).resolve().parents[1] / "spec/.lake/build/bin/mochi"


def run(root, *args, code=0, errors=False):
    # The fixture must not inherit the caller's PATH, but "/usr/bin:/bin" encodes an
    # FHS layout and on a host without one it contains no curl at all -- which is how gc
    # came to report "kept (status unavailable or timed out)" for a missing binary.
    # Name what the code under test spawns instead: curl for the remote read, stat and
    # mktemp for gc's own identity and quarantine steps.
    env = dict(HOME=str(root), PATH=path_for("curl", "stat", "mktemp"), MOCHI_CACHE=str(root / "cache"),
               MOCHI_DISK_FLOOR="0", MOCHI_TELEMETRY="0", MOCHI_AUTO_UPGRADE="0",
               LEAN_NUM_THREADS="2", NO_PROXY="*")
    result = subprocess.run([MOCHI, *args], cwd=root, env=env, capture_output=True,
                            text=True, timeout=20)
    assert result.returncode == code, (args, result)
    return result.stdout + (result.stderr if errors else "")


def gc(root, *args, code=0):
    return run(root, "workspace", "gc", "--dry-run", *args, code=code)


def age_tree(path, hours):
    t = time.time() - hours * 3600
    for entry in [*path.rglob("*"), path]:
        os.utime(entry, (t, t), follow_symlinks=False)


def local(root):
    (root / "src").mkdir()
    (root / "src/tracked").write_text("original")
    run(root, "init")
    run(root, "snapshot", "--agent", "fixture", "src")
    for name in ("clean", "edited", "extra", "unknown", "recent", "future"):
        run(root, "workspace", "new", name, "--base", "1")
    ws = root / "ws"
    (ws / "edited/tracked").write_text("changed")
    (ws / "extra/untracked").write_bytes(b"\x00private edit")
    (ws / "recent/untracked").write_text("keep")
    (ws / "unknown/.mochi/base").write_text("invalid\n")
    for name in ("edited", "extra", "unknown", "recent"):
        build = ws / name / "spec/.lake/build"
        build.mkdir(parents=True)
        (build / "object").write_bytes(b"x" * 4096)
    for path in ws.iterdir():
        age_tree(path, 25)
    (ws / "recent/spec/.lake/build/object").touch()
    age_tree(ws / "future", -1)
    (ws / "alias").symlink_to(ws / "clean", target_is_directory=True)
    out = gc(root, "--idle", "1")
    assert "clean: would remove (no edits" in out, out
    for name in ("edited", "extra"):
        assert name + ": would remove its build outputs" in out, out
    assert "unknown: kept (status unavailable" in out, out
    assert "recent: kept (recently used" in out, out
    assert "alias: kept (could not determine" in out, out
    # Reversing the thresholds must still inspect idle dirty candidates.
    out = gc(root, "--idle", "1", "--grace", "48", "--discard-unlanded")
    assert "clean: kept (no edits" in out, out
    assert "extra: would remove with its unlanded edits" in out, out
    assert "unknown: kept (status unavailable" in out, out
    out = gc(root, "--idle", "0")
    assert "recent: would remove its build outputs" in out, out
    out = gc(root, "--grace", "0")
    assert "extra: kept (edits not on main" in out, out
    assert "future: kept (recently used" in out, out
    assert (ws / "extra/untracked").read_bytes() == b"\x00private edit"
    assert (ws / "edited/tracked").read_text() == "changed"
    assert (ws / "clean/tracked").is_file()
    assert (ws / "extra/spec/.lake/build/object").is_file()
    for value in ("0", "-1", "bad"):
        gc(root, "--status-timeout", value, code=2)


def served(root):
    calls = []
    release = threading.Event()
    stall = None

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_GET(self):
            calls.append(self.path)
            if self.path == stall:
                release.wait(10)
                return
            if stall == "/api/cli/status" and self.path == "/api/cli/basis/1":
                self.send_response(200)
                self.end_headers()
                self.wfile.write(b"\x01\x00")  # StatusRefs.basisB (change 1, empty tree)
                return
            self.send_response(503)
            self.end_headers()

        def do_POST(self):
            self.rfile.read(int(self.headers["Content-Length"]))
            self.do_GET()

    with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        try:
            d = root / "ws/a"
            (d / ".mochi").mkdir(parents=True)
            (d / ".mochi/base").write_text("1\n")
            (d / ".mochi/remote").write_text(f"http://127.0.0.1:{server.server_port}\n")
            (d / "untracked").write_text("keep")
            assert "status skipped" in gc(root)
            assert not calls, calls
            paths = ["/api/project", "/api/cli/basis/1", "/api/v1"]
            for stall in (None, *paths, "/api/cli/status"):
                calls.clear()
                started = time.monotonic()
                out = gc(root, "--grace", "0", "--idle", "0", "--discard-unlanded",
                         "--status-timeout", "1")
                assert time.monotonic() - started < 7, (stall, calls)
                if stall == "/api/cli/status":
                    assert calls == paths[:2] + [stall], calls
                else:
                    assert calls == (paths[:paths.index(stall)+1] if stall else paths), calls
                assert "a: kept (status unavailable" in out and "would free 0 KB" in out, out
                assert (d / "untracked").read_text() == "keep"
        finally:
            release.set()
            server.shutdown()


def races(root):
    # The server has the complete status request when it runs the writer.
    # Reply with Wire.Resp.acts [out JSON, exit 0] for the pre-edit tree.
    d = root / "ws/a"
    (d / ".mochi").mkdir(parents=True)
    marker = d / ".mochi/base"
    marker.write_text("1\n")
    edit = d / "untracked"
    edit.write_text("old")
    lake = d / "spec/.lake"
    lake.mkdir(parents=True)
    obj = lake / "object"
    obj.write_bytes(b"x" * 4096)
    second = d / ".lake"
    second.mkdir()
    (second / "object").write_bytes(b"z" * 1024)
    calls = []

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_GET(self):
            self.send_response(404)
            self.end_headers()

        def do_POST(self):
            req = self.rfile.read(int(self.headers["Content-Length"]))
            change()
            calls.append(self.path)
            data = b'{"ok":true,"workspace":"a","clean":false,"base":1,"exit":0}'
            self.send_response(200)
            self.end_headers()
            self.wfile.write(bytes([req[0], 0, 2, 0, len(data)]) + data + b"\x07\x00")

    def replace_workspace():
        d.rename(root / "original")
        shutil.copytree(root / "original", d, copy_function=shutil.copy2)

    with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        try:
            (d / ".mochi/remote").write_text(f"http://127.0.0.1:{server.server_port}\n")
            change = lambda: None
            age_tree(d, 200)
            assert "would remove its build outputs 5 KB" in gc(root)
            with marker.open() as lock:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                assert "busy" in gc(root, "--discard-unlanded")
            for change, flags in [
                (lambda: edit.write_text("new"), ["--discard-unlanded"]),
                (lambda: obj.write_text("building"), []),
                (replace_workspace, ["--discard-unlanded"]),
            ]:
                age_tree(d, 200)
                calls.clear()
                out = gc(root, *flags)
                assert calls == ["/api/v1"], (calls, out)
                assert "changed" in out and "would free 0 KB" in out, out
                assert edit.read_text() == "new"
                assert obj.exists() and (second / "object").is_file()
        finally:
            server.shutdown()


def remove(root):
    # All removals here use a new local store inside TemporaryDirectory.
    (root / "src").mkdir()
    (root / "src/tracked").write_text("original")
    run(root, "init")
    run(root, "snapshot", "--agent", "fixture", "src")
    ws = root / "ws"
    for name in ("clean", "dirty"):
        run(root, "workspace", "new", name, "--base", "1")
        for rel in (".lake", "spec/.lake"):
            (ws / name / rel).mkdir(parents=True)
            (ws / name / rel / "object").write_bytes(b"x" * 4096)
    edit = ws / "dirty/untracked"
    edit.write_text("keep")
    for d in ws.iterdir():
        age_tree(d, 200)
    out = run(root, "workspace", "gc", errors=True)
    assert not (ws / "clean").exists(), out
    assert edit.read_text() == "keep" and not list(ws.rglob(".lake")), out
    assert not list(ws.rglob(".mochi-gc-*")), out
    age_tree(ws / "dirty", 200)
    out = run(root, "workspace", "gc", "--discard-unlanded", errors=True)
    assert not list(ws.iterdir()), out
    run(root, "workspace", "new", "ordinary", "--base", "1")
    (ws / "ordinary/extra").write_text("keep")
    run(root, "workspace", "rm", "ordinary", code=1)
    assert (ws / "ordinary/extra").read_text() == "keep"
    run(root, "workspace", "rm", "ordinary", "--discard-unlanded")
    assert not list(ws.iterdir())


def rescue(root, reuse=False, swap=False):
    # Isolate the two reasons to keep the old tree. Change a file in place
    # after admission OR recreate the original path during the final scan.
    d = root / "ws/a"
    (d / ".mochi").mkdir(parents=True)
    (d / ".mochi/base").write_text("1\n")
    edit = d / "untracked"
    edit.write_text("old")
    lake = d / ".lake"
    lake.mkdir()
    for i in range(500):
        (lake / str(i)).write_bytes(b"x" * 8)
    calls = []
    ready = threading.Event()
    made = threading.Event()

    def writer():
        if not ready.wait(10):
            return
        end = time.monotonic() + 10
        while time.monotonic() < end:
            try:
                d.mkdir()
            except FileExistsError:
                time.sleep(0.001)
                continue
            edit.write_text("replacement")
            made.set()
            return

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_GET(self):
            self.send_response(404)
            self.end_headers()

        def do_POST(self):
            req = self.rfile.read(int(self.headers["Content-Length"]))
            calls.append(self.path)
            if len(calls) == 1:
                data = b'{"ok":true,"workspace":"a","clean":false,"base":1,"exit":0}'
                action = bytes([0, len(data)]) + data
            else:
                if swap:
                    d.rename(root / "saved")
                    (d / ".mochi").mkdir(parents=True)
                    (d / ".mochi/base").write_text("1\n")
                    edit.write_text("replacement")
                elif reuse:
                    ready.set()
                else:
                    with edit.open("r+") as f:
                        f.write("new")
                action = b"\x06\x04ws/a"  # Wire.Action.rmtree
            self.send_response(200)
            self.end_headers()
            self.wfile.write(bytes([req[0], 0, 2]) + action + b"\x07\x00")

    with ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        worker = threading.Thread(target=writer)
        if reuse:
            worker.start()
        try:
            (d / ".mochi/remote").write_text(f"http://127.0.0.1:{server.server_port}\n")
            age_tree(d, 200)
            out = run(root, "workspace", "gc", "--discard-unlanded", errors=True)
        finally:
            server.shutdown()
            if reuse:
                worker.join()
    assert calls == ["/api/v1", "/api/v1"], (calls, out)
    if swap:
        assert edit.read_text() == "replacement", out
        assert (root / "saved/untracked").read_text() == "old", out
        assert not list((root / "ws").glob(".mochi-gc-*")), out
        assert "target replaced or missing before rename" in out and "freed 0 KB" in out, out
        return
    if reuse:
        assert made.is_set() and edit.read_text() == "replacement", out
    else:
        assert not d.exists(), out
    copies = list((root / "ws").glob(".mochi-gc-*/tree"))
    assert len(copies) == 1, out
    saved = copies[0]
    assert (saved / "untracked").read_text() == ("old" if reuse else "new")
    assert saved.parent.stat().st_mode & 0o077 == 0
    assert f"preserved at {saved.relative_to(root)}" in out and "freed 0 KB" in out, out


def replace_before_rename(root):
    rescue(root, swap=True)


def reuse_name(root):
    rescue(root, reuse=True)


def restart_build(root):
    (root / "src").mkdir()
    (root / "src/tracked").write_text("original")
    run(root, "init")
    run(root, "snapshot", "--agent", "fixture", "src")
    run(root, "workspace", "new", "a", "--base", "1")
    d = root / "ws/a"
    (d / "untracked").write_text("keep")
    lake = d / "spec/.lake"
    lake.mkdir(parents=True)
    for i in range(1200):
        (lake / str(i)).write_text("old")
    age_tree(d, 200)
    done = threading.Event()

    def restart():
        while not done.is_set():
            try:
                lake.mkdir()
            except FileExistsError:
                time.sleep(0.001)
                continue
            (lake / "new").write_text("new")
            return

    worker = threading.Thread(target=restart)
    worker.start()
    try:
        out = run(root, "workspace", "gc", errors=True)
    finally:
        done.set()
        worker.join()
    assert (lake / "new").read_text() == "new", out
    copies = list(lake.parent.glob(".mochi-gc-*/.lake"))
    assert len(copies) == 1, out
    saved = copies[0]
    assert f"preserved at {saved.relative_to(root)}" in out, out
    # A later sweep must not reclaim a pending rescue, even on explicit discard.
    age_tree(d, 200)
    out = run(root, "workspace", "gc", "--discard-unlanded", errors=True)
    assert "freed 0 KB" in out, out
    assert (saved / "0").read_text() == "old"
    assert (lake / "new").read_text() == "new"
    assert (d / "untracked").read_text() == "keep"


if __name__ == "__main__":
    for test in (local, races, remove, rescue, replace_before_rename, reuse_name, restart_build, served):
        with tempfile.TemporaryDirectory() as tmp:
            test(Path(tmp))
        print(test.__name__, "passed")
