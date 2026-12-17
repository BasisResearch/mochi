#!/usr/bin/env python3
"""Exercise a real multi-head view on private copies; force complete RPCs.

The source store is read only. Boot and fixture construction are outside the
request clock. The process sampler follows only the daemon's own descendants.
"""
import argparse
import hashlib
import http.client
import json
import os
from pathlib import Path
import shutil
import signal
import socket
import stat
import subprocess
import sys
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parents[3]


def env():
    e = dict(os.environ, LEAN_NUM_THREADS="6", MOCHI_LEAN_THREADS="6",
             MOCHI_AUTO_UPGRADE="0", MOCHI_RESOLVE_RETRY="0", MOCHI_DISK_FLOOR="1G")
    for k in ("MOCHI_REMOTE", "MOCHI_TOKEN", "MOCHID_FOOTPRINT", "MOCHI_FOOTPRINT", "MOCHI_MAPPED", "MOCHI_HOT"):
        e.pop(k, None)
    return e


def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def copy_store(src, dest):
    (dest / ".mochi").mkdir(parents=True)
    for name in ("objects", "log"):
        subprocess.run(["cp", "-a", "--reflink=auto", str(src / ".mochi" / name),
                        str(dest / ".mochi" / name)], check=True)


def invoke(argv, cwd, timeout=900, allowed=(0,)):
    r = subprocess.run([str(x) for x in argv], cwd=cwd, env=env(), capture_output=True, timeout=timeout)
    assert r.returncode in allowed, (argv, r.returncode, r.stdout[-500:], r.stderr[-1000:])
    return r


def rss(pid, field="VmRSS:"):
    try:
        status = Path(f"/proc/{pid}/stat").read_text().rsplit(")", 1)[1].split()[0]
        if status == "Z":
            return 0
        for line in Path(f"/proc/{pid}/status").read_text().splitlines():
            if line.startswith(field):
                return int(line.split()[1])
    except (OSError, ValueError):
        pass
    return 0


def descendants(pid):
    found = [pid]
    children = set()
    try:
        # Linux children is per *thread*: Lean's planning fork runs on an IO
        # worker, so the main thread's children file can be empty throughout.
        for task in Path(f"/proc/{pid}/task").iterdir():
            try:
                children.update(int(p) for p in (task / "children").read_text().split())
            except OSError:
                pass
        for child in children:
            found.extend(descendants(child))
    except OSError:
        pass
    return found


def verify_sampler():
    if not Path("/proc/self/task").is_dir():
        return  # Byte-level tests are portable; RSS measurement is Linux-only.
    ready, release = threading.Event(), threading.Event()
    state = {}

    def worker():
        p = subprocess.Popen([sys.executable, "-c",
                              "import time; x=bytearray(16*1024*1024); x[::4096]=b'x'*4096; print('ready',flush=True); time.sleep(30)"],
                             stdout=subprocess.PIPE)
        try:
            state["pid"] = p.pid
            state["ready"] = p.stdout.readline() == b"ready\n"
            ready.set()
            release.wait(5)
        finally:
            if p.poll() is None:
                p.terminate()
            p.wait()
            p.stdout.close()

    t = threading.Thread(target=worker)
    t.start()
    try:
        assert ready.wait(5) and state.get("ready"), "sampler fixture did not start"
        assert state["pid"] in descendants(os.getpid()), "sampler misses children forked by worker threads"
        assert rss(state["pid"], "VmHWM:") > 16*1024, "sampler did not read child high-water RSS"
    finally:
        release.set()
        t.join(timeout=5)
        assert not t.is_alive(), "sampler fixture thread was not reaped"


def manifest(ws):
    result = {}
    for p in sorted(ws.rglob("*")):
        rel = p.relative_to(ws).as_posix()
        if rel.startswith(".mochi/") and rel not in (".mochi/base", ".mochi/modes"):
            continue
        s = p.lstat()
        if stat.S_ISREG(s.st_mode):
            result[rel] = [stat.S_IMODE(s.st_mode), sha(p)]
        elif stat.S_ISLNK(s.st_mode):
            result[rel] = ["link", os.readlink(p)]
    return result


def arm(binary, fixture, out, mapped, require_route, requests=(), conflict=False):
    print(f"start {out.name}: mapped={mapped}", flush=True)
    out.mkdir()
    store = out / "server"
    copy_store(fixture, store)
    before = {n: sha(store / ".mochi" / n) for n in ("objects", "log")}
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    log = out / "daemon.log"
    args = [str(binary / "mochid"), "serve", "--hot", "--port", str(port),
            "--footprint" if mapped else "--no-mapped"]
    boot = time.monotonic()
    with log.open("wb") as f:
        proc = subprocess.Popen(args, cwd=store, env=env(), stdout=f, stderr=f, start_new_session=True)
    active = threading.Event()
    peaks = dict(parent_kib=0, child_kib=0, child_hwm_kib=0, aggregate_kib=0)

    def sample():
        while active.is_set():
            values = [(p, rss(p)) for p in descendants(proc.pid)]
            peaks["parent_kib"] = max(peaks["parent_kib"], rss(proc.pid))
            peaks["child_kib"] = max(peaks["child_kib"], max((r for p, r in values if p != proc.pid), default=0))
            peaks["child_hwm_kib"] = max(peaks["child_hwm_kib"],
                                        max((rss(p, "VmHWM:") for p, _ in values if p != proc.pid), default=0))
            peaks["aggregate_kib"] = max(peaks["aggregate_kib"], sum(r for _, r in values))
            time.sleep(.01)

    try:
        while "ready on" not in log.read_text(errors="replace"):
            assert proc.poll() is None and time.monotonic() - boot < 900, log.read_text()[-1500:]
            time.sleep(.1)
        boot_s = time.monotonic() - boot
        ready_kib = rss(proc.pid)
        print(f"ready {out.name}: boot_s={boot_s:.3f}", flush=True)
        active.set()
        thread = threading.Thread(target=sample)
        thread.start()
        client = out / "client"
        client.mkdir()
        start = time.monotonic()
        r = invoke([binary / "mochi", "workspace", "new", "view-check", "--base", "head", "--view",
                    "--remote", f"http://127.0.0.1:{port}"], client)
        wall_s = time.monotonic() - start
        active.clear()
        thread.join()
        (out / "client.out").write_bytes(r.stdout)
        (out / "client.err").write_bytes(r.stderr)
        wire = []
        for mode, body in requests:
            conn = http.client.HTTPConnection("127.0.0.1", port, timeout=900)
            try:
                conn.request("POST", "/api/v1", body,
                             {"Content-Type": "application/octet-stream"})
                response = conn.getresponse()
                payload = response.read()
                assert response.status == 200, (mode, response.status, payload[-500:])
                assert payload[:2] == body[:1] + b"\x00" and b"p7-view-0.txt" in payload, "raw reply is not a checkout"
                (out / f"wire-{mode}.bin").write_bytes(payload)
                wire.append(dict(mode=mode, status=response.status,
                                 headers=response.getheaders(), bytes=len(payload),
                                 sha256=hashlib.sha256(payload).hexdigest()))
            finally:
                conn.close()
        after = {n: sha(store / ".mochi" / n) for n in before}
        assert before == after, "read-only view changed objects/log"
        m = manifest(client / "ws/view-check")
        assert "p7-view-0.txt" in m and "p7-view-1.txt" in m
        if conflict:
            sides = [p.read_bytes() for p in (client / "ws/view-check").rglob("p7-view-0.txt*")
                     if p.is_file() and not p.is_symlink()]
            assert any(b"left view conflict" in s for s in sides), "left side lost"
            assert any(b"right view conflict" in s for s in sides), "right side lost"
        else:
            assert (client / "ws/view-check/p7-view-0.txt").read_text() == "non-empty concurrent side 0"
        assert (client / "ws/view-check/p7-view-0.txt").stat().st_mode & stat.S_IXUSR
        assert (client / "ws/view-check/p7-view-2.txt").is_symlink()
        assert os.readlink(client / "ws/view-check/p7-view-2.txt") == "p7-view-0.txt"
        route = "workspace-view answered by wsFootAttempt in" in log.read_text()
        result = dict(wall_s=wall_s, boot_s=boot_s, ready_kib=ready_kib, peaks=peaks,
                      mapped=mapped, reader_reply=route, store_unchanged=True,
                      manifest=m, wire=wire, binaries={n: sha(binary / n) for n in ("mochi", "mochid")})
        (out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
        assert not require_route or route, "multi-head view did not use the mapped reader byte reply"
        print(f"done {out.name}: wall_s={wall_s:.3f} reader_reply={route}", flush=True)
        return result
    except BaseException as e:
        failure = dict(error=str(e), peaks=dict(peaks), mapped=mapped,
                       request_wall_s=time.monotonic()-start if "start" in locals() else None)
        (out / "failure.json").write_text(json.dumps(failure, indent=2) + "\n")
        raise
    finally:
        active.clear()
        if "thread" in locals():
            thread.join(timeout=2)
        if proc.poll() is None:
            os.killpg(proc.pid, signal.SIGTERM)
        try:
            proc.wait(timeout=10)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--bin", type=Path, default=ROOT / "spec/.lake/build/bin")
    a.add_argument("--checker", type=Path)
    a.add_argument("--source", type=Path)
    a.add_argument("--out", type=Path)
    a.add_argument("--before-bin", type=Path)
    a.add_argument("--mapped-only", action="store_true")
    a.add_argument("--skip-oracle", action="store_true")
    args = a.parse_args()
    verify_sampler()
    out = args.out or Path(tempfile.mkdtemp(prefix="c27-view-merged-"))
    out.mkdir(exist_ok=True)
    checker = (args.checker or args.bin / "viewmergedcheck").resolve()
    fixture = out / "fixture"
    source_hashes = None
    if args.source:
        source_hashes = {n: sha(args.source / ".mochi" / n) for n in ("objects", "log")}
        copy_store(args.source, fixture)
    else:
        fixture.mkdir()
        invoke([args.bin / "mochi", "init"], fixture)
        r = invoke([checker, "check", fixture], out)
        (out / "empty-oracle.log").write_bytes(r.stdout + r.stderr)
        assert b"mismatches 0" in r.stdout
    r = invoke([checker, "fixture", fixture], out)
    (out / "fixture.log").write_bytes(r.stdout + r.stderr)
    results = {}
    requests = []
    if not args.source:
        for mode in ("text", "json"):
            p = out / f"request-{mode}.bin"
            invoke([checker, "request", p, mode], out)
            requests.append((mode, p.read_bytes()))
    results["mapped"] = arm(args.bin.resolve(), fixture, out / "mapped", True, True, requests)
    if args.before_bin:
        try:
            results["before"] = arm(args.before_bin.resolve(), fixture, out / "before", True, False, requests)
        except (AssertionError, subprocess.TimeoutExpired) as e:
            failure = out / "before/failure.json"
            results["before"] = json.loads(failure.read_text()) if failure.exists() else dict(error=str(e))
            (out / "before/error.txt").write_text(str(e) + "\n")
    if not args.mapped_only:
        results["loaded"] = arm(args.bin.resolve(), fixture, out / "loaded", False, False, requests)
        assert results["loaded"]["manifest"] == results["mapped"]["manifest"], "loaded/mapped checkout mismatch"
        assert results["loaded"]["wire"] == results["mapped"]["wire"], "loaded/mapped text or JSON HTTP bytes differ"
    if args.before_bin and "manifest" in results["before"]:
        assert results["before"]["manifest"] == results["mapped"]["manifest"], "old/new checkout mismatch"
    if not args.skip_oracle:
        r = invoke([checker, "check", fixture], out, timeout=1800)
        (out / "oracle.log").write_bytes(r.stdout + r.stderr)
        assert b"mismatches 0" in r.stdout, r.stdout[-1000:]
        assert b"ordered_head_differs true" in r.stdout
    if not args.source and not args.mapped_only:
        c = out / "conflict-fixture"
        copy_store(fixture, c)
        for side in ("left", "right"):
            invoke([args.bin / "mochi", "--no-mapped", "workspace", "new", side, "--base", "3"], c)
            (c / f"ws/{side}/p7-view-0.txt").write_text(f"{side} view conflict\n")
        for side in ("left", "right"):
            invoke([args.bin / "mochi", "--no-mapped", "land", side], c, allowed=(0, 3))
        cm = arm(args.bin.resolve(), c, out / "conflict-mapped", True, True, requests, True)
        cl = arm(args.bin.resolve(), c, out / "conflict-loaded", False, False, requests, True)
        assert cm["manifest"] == cl["manifest"] and cm["wire"] == cl["wire"], "conflicting view differs between readers"
        r = invoke([checker, "check", c], out)
        (out / "conflict-oracle.log").write_bytes(r.stdout + r.stderr)
        assert b"mismatches 0" in r.stdout
        results["conflict-mapped"], results["conflict-loaded"] = cm, cl
    if args.source:
        assert source_hashes == {n: sha(args.source / ".mochi" / n) for n in source_hashes}
    (out / "evidence.json").write_text(json.dumps(dict(source_hashes=source_hashes, results=results), indent=2) + "\n")
    print(json.dumps({k: {n: v for n, v in row.items() if n not in ("manifest", "binaries", "wire")} for k, row in results.items()}))
    print("mismatches 0; mapped multi-head reply uses reader; objects/log unchanged")


if __name__ == "__main__":
    main()
