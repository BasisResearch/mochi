#!/usr/bin/env python3
"""Compare two mochid executables on private loopback stores. Python 3.9+, POSIX.
Usage: python3 land-bench.py MOCHI BEFORE AFTER NEW_DIR [--docs-only] [--per-kind N] [--combined] [--mixed]
On macOS put GNU chmod first on PATH. Use the same timing instrumentation on
both builds. An absent phase is omitted. RSS includes shared pages and may miss
short-lived children. The Lean workload measures source edits, not elaboration.
"""
import argparse
import concurrent.futures
import contextlib
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import socket
import statistics
import subprocess
import sys
import threading
import time


def save(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree(root):
    return {str(f.relative_to(root)): (digest(f), bool(f.stat().st_mode & 0o111))
            for f in root.rglob("*") if ".mochi" not in f.relative_to(root).parts and f.is_file()}


docs_only = False


def text(kind, i, k):
    if kind == "doc" or docs_only:
        return f"# Example {i:03d}\n\nRevision {k:02d}.\n" + "".join(
            f"Item {j:02d} in chapter {i:03d} describes a separate example.\n" for j in range(12))
    imports = f"import Bench.M{(i-1)//2:03d}\n" if i else ""
    proofs = "".join(f"theorem step{j} (n : Nat) : n + 0 = n := by " +
                     ("exact Nat.add_zero n" if j == k else "rfl") + "\n" for j in range(10))
    return f"{imports}\nnamespace Example{i:03d}\n{proofs}end Example{i:03d}\n"


def path(kind, i):
    if docs_only and kind == "lean":
        return f"guides/G{i:03d}.md"
    return f"Bench/M{i:03d}.lean" if kind == "lean" else f"docs/M{i:03d}.md"


def memory(pid):
    """Sample daemon and direct children in bytes. Zero means unavailable."""
    if sys.platform == "darwin":
        lib = ctypes.CDLL("/usr/lib/libproc.dylib")
        ids = (ctypes.c_int * 64)()
        lib.proc_listchildpids(pid, ids, ctypes.sizeof(ids))

        def rss(n):
            info = (ctypes.c_uint64 * 32)()
            return info[1] if lib.proc_pidinfo(n, 4, 0, info, ctypes.sizeof(info)) >= 16 else 0
    elif sys.platform.startswith("linux"):
        ids = set()
        for f in Path(f"/proc/{pid}/task").glob("*/children"):
            with contextlib.suppress(OSError):
                ids.update(map(int, f.read_text().split()))

        def rss(n):
            try:
                return int(Path(f"/proc/{n}/statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
            except (OSError, IndexError):
                return 0
    else:
        return 0, 0
    return rss(pid), sum(rss(n) for n in ids if n > 0)


@contextlib.contextmanager
def serve(exe, root, env, tag):
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    log = root / (tag + ".log")
    cmd = [exe, "serve", "--footprint", "--hot", "--plan-pool", "2", "--port", str(port)]
    with log.open("wb") as stream:
        p = subprocess.Popen(cmd, cwd=root/"store", env=env, stdout=stream,
                             stderr=subprocess.STDOUT, start_new_session=True)
        try:
            for _ in range(600):
                if p.poll() is not None:
                    raise RuntimeError(log.read_text())
                if f"ready on 127.0.0.1:{port} (footprint;" in log.read_text():
                    yield f"http://127.0.0.1:{port}", p
                    return
                time.sleep(.05)
            raise TimeoutError(log)
        finally:
            if p.poll() is None:
                os.killpg(p.pid, signal.SIGTERM)
                try:
                    p.wait(5)
                except subprocess.TimeoutExpired:
                    os.killpg(p.pid, signal.SIGKILL)
                    p.wait()


def run(out, label, mode, combined=False, mixed=False):
    kinds = ("doc", "lean", "mixed") if mixed else ("doc", "lean")
    root = out / (label + ("-mode" if mode else "-content"))
    db = root/"store"/".mochi"
    db.mkdir(parents=True)
    client = root/"client"
    client.mkdir()
    env = environment(root)
    files = [db/"log", db/"objects"]
    for f in files:
        shutil.copyfile(out/"seed"/".mochi"/f.name, f)
    expected = tree(out/"src")
    rows, receipts = [], {}
    journal = root/"run.log"

    def cli(name, *args):
        assert daemon.poll() is None
        start = time.monotonic_ns()
        r = subprocess.run([out/"mochi", *args, "--json", "--remote", url], cwd=client,
                           capture_output=True, timeout=90, env=env)
        elapsed = round((time.monotonic_ns()-start)/1e6, 3)
        (root/(name+".out")).write_bytes(r.stdout)
        (root/(name+".err")).write_bytes(r.stderr)
        assert r.returncode == 0, (name, r.stdout, r.stderr)
        return elapsed, r.stdout.decode().splitlines()

    def ws(w):
        return client/"ws"/w

    def base(w):
        return int((ws(w)/".mochi/base").read_text())

    def checkout(w):
        cli("new-"+w, "workspace", "new", w, "--base", "head")
        assert tree(ws(w)) == expected, w

    def edit(w, kind, i, k, toggle):
        if kind == "mixed":
            # Reserve disjoint indices. One request edits two source files
            # and (in the mode series) toggles both bits in one companion.
            for part in ("doc", "lean"):
                edit(w, part, i + 32, k, toggle)
            return
        key = path(kind, i)
        f = ws(w)/key
        assert digest(f) == expected[key][0]
        if toggle:
            f.chmod(0o644 if expected[key][1] else 0o755)
        if not toggle or combined:
            f.write_text(text(kind, i, k))
        expected[key] = (digest(f), bool(f.stat().st_mode & 0o111))

    def submit(group, w, intent, toggle, barrier=None):
        old = base(w)
        if barrier:
            barrier.wait(10)
        wall, lines = cli(group+w, "land", "--agent", w, "--intent", intent, w)
        reply = json.loads(lines[0])
        n = reply["change"]
        assert reply["committed"] and reply["flags"] == ["clean"] and old < n == base(w), lines
        assert lines[1:] == ([f"change {n+1} landed"] if toggle else []), lines
        return w, old, wall, lines

    def measure(group, jobs):
        for w, kind, i, k in jobs:
            edit(w, kind, i, k, mode)
        offset = journal.stat().st_size
        sizes = [f.stat().st_size for f in files]
        stop = threading.Event()
        peaks = [0, 0, 0]

        def watch():
            while not stop.is_set():
                a, b = memory(daemon.pid)
                peaks[:] = map(max, peaks, (a, b, a+b))
                stop.wait(.002)

        barrier = threading.Barrier(len(jobs))
        with concurrent.futures.ThreadPoolExecutor(len(jobs)+1) as pool:
            monitor = pool.submit(watch)
            try:
                tasks = [pool.submit(submit, group, w, f"{kind} revision {k}", mode, barrier)
                         for w, kind, i, k in jobs]
                results = [t.result() for t in tasks]
            finally:
                stop.set()
                monitor.result()
        # The daemon logs completion after sending the reply. A delayed
        # setup request can appear here, so match the trial's workspaces.
        wanted = {w for w, *_ in jobs}
        deadline = time.monotonic() + 5
        while True:
            log = journal.read_bytes()[offset:].decode()
            requests = [dict(re.findall(r"(\w+)=(\S+)", line)) for line in log.splitlines()
                        if "request id=" in line and "kind=agent:land " in line and "outcome=" in line]
            requests = [r for r in requests if r.get("ws") in wanted]
            if len(requests) >= len(jobs) or time.monotonic() >= deadline:
                break
            time.sleep(.01)
        inputs = [line for line in log.splitlines() if "plan inputs kind=agent:land" in line]
        assert len(inputs) == len(jobs) and all("prov=true" in line for line in inputs), log
        plans = re.findall(r"agent:land planned by planSharedLand in (\d+) ms \(child=true\)", log)
        assert len(plans) == len(jobs), log
        assert len(requests) == len(jobs), log
        if len(jobs) > 1:
            # Either writer may win. Their batches must occupy adjacent,
            # non-overlapping ranges in the store despite the common base.
            start = results[0][1] + 1
            step = 2 if mode else 1
            assert sorted(json.loads(x[3][0])["change"] for x in results) == [
                start + j*step for j in range(len(jobs))], results
        growth = {f.name+"_bytes": f.stat().st_size-n for f, n in zip(files, sizes)}
        assert min(growth.values()) > 0
        rss = {key: round(v/2**20, 2) for key, v in
               zip(("parent_MiB", "children_MiB", "sum_MiB"), peaks) if v}
        for w, old, wall, lines in results:
            req, = [r for r in requests if r["ws"] == w]
            assert req["outcome"] == "answered"
            times = {k: int(v) for k, v in req.items() if k.endswith("_ms") or k in ("ms", "concurrent")}
            if len(jobs) == 1:
                times.setdefault("plan_ms", int(plans[0]))
                receipts[group] = [old, lines, growth]
            lag = json.loads(lines[0])["change"]-old-1
            if group.startswith("old"):
                assert lag == 2 if mode else lag >= 2
            rows.append(dict(group=group, ws=w, behind=lag, wall_ms=wall, **times, **rss, **growth))
        save(root/"rows.json", rows)

    with serve(out/label, root, env, "run") as (url, daemon):
        if not mode:
            checkout("solo")
        for i in range(1, 7):
            if not mode and i % 2 == 0:
                checkout(f"old{i}")
                checkout(f"lag{i}")
                if mixed:
                    checkout(f"both{i}")
            for kind in (kinds if i % 2 else reversed(kinds)):
                w = f"solo{i}{kind}" if mode else "solo"
                if mode:
                    checkout(w)
                measure(("warm" if i == 1 else str(i))+kind, [(w, kind, 3, i)])
        if mode:
            checkout("checkhead")
            for n, kind in enumerate(kinds + kinds[::-1] + kinds):
                w = ("old" if kind == "doc" else "lag")+str(10+n)
                mover = f"move{n}"
                checkout(w)
                checkout(mover)
                for i in range(2):
                    edit(mover, "doc", 255, 2*n+i+1, False)
                    submit(str(i), mover, f"advance {i}", False)
                measure(f"old{kind}{n}", [(w, kind, 10+n, 1)])
        else:
            for i in (6, 4, 2):
                jobs = [(f"old{i}", "doc", i, 1), (f"lag{i}", "lean", i, 1)]
                if mixed:
                    jobs.append((f"both{i}", "mixed", i, 1))
                for job in (jobs[::-1] if i == 4 else jobs):
                    measure("old"+job[1]+str(i), [job])
        checkout("left")
        checkout("right")
        assert base("left") == base("right")
        measure("pair", [("left", "doc", 3, 7), ("right", "lean", 3, 7)])
    with serve(out/label, root, env, "restart") as (url, daemon):
        checkout("verify")
        save(root/"verified.json", expected)
        receipts["restart"] = [base("verify"), expected]
    for age in ("fresh", "old"):
        for kind in kinds:
            sample = [r for r in rows if kind in r["group"] and
                      r["group"].startswith("old" if age == "old" else tuple("23456"))]
            assert len(sample) == (3 if age == "old" else 5)
            med = {k: statistics.median(r[k] for r in sample)
                   for k in sorted(set.intersection(*(set(r) for r in sample))) if k not in ("group", "ws")}
            print(root.name, age, kind, json.dumps(med), flush=True)
    for row in rows:
        if row["group"] == "pair":
            print(root.name, "pair (RSS and growth shared)", json.dumps(row))
    return receipts


def environment(root):
    home = root/"home"
    home.mkdir()
    return dict(HOME=str(home), PATH=os.environ["PATH"], LC_ALL="C", NO_PROXY="127.0.0.1")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("mochi", "before", "after", "out"):
        parser.add_argument(name, type=Path)
    global docs_only
    parser.add_argument("--docs-only", action="store_true",
                        help="Use a second Markdown directory instead of Lean")
    parser.add_argument("--combined", action="store_true",
                        help="Edit the same file’s contents with each mode toggle")
    parser.add_argument("--mixed", action="store_true",
                        help="Also edit Markdown and Lean together (requires --combined)")
    parser.add_argument("--per-kind", type=int, default=256)
    args = parser.parse_args()
    if args.per_kind < 256:
        parser.error("the fixture uses file 255")
    if args.mixed and (args.docs_only or not args.combined):
        parser.error("--mixed needs both source kinds and --combined")
    docs_only = args.docs_only
    if docs_only:
        print("Markdown only. The lean series edits guides/*.md.")

    out = args.out.resolve()
    out.mkdir()
    hashes = {}
    for name in ("mochi", "before", "after"):
        shutil.copy2(getattr(args, name), out/name)
        hashes[name] = digest(out/name)
    seed = out/"seed"
    seed.mkdir()
    env = environment(seed)
    for kind in ("doc", "lean"):
        for i in range(args.per_kind):
            f = out/"src"/path(kind, i)
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_text(text(kind, i, 0))
    for command in [["init"], ["snapshot", "--agent", "fixture", "--intent", "seed", "../src"]]:
        subprocess.run([out/"mochi", *command], env=env, cwd=seed, check=True, timeout=90)
    for name in ("log", "objects"):
        hashes[name] = digest(seed/".mochi"/name)
    save(out/"hashes.json", hashes)
    for mode in (False, True):
        before = run(out, "before", mode, args.combined, args.mixed)
        after = run(out, "after", mode, args.combined, args.mixed)
        assert before == after, [k for k in before if before[k] != after[k]]
    print("Serial receipts, growth, restart file hashes and executable bits match.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()

