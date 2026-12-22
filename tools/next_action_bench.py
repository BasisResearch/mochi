#!/usr/bin/env python3
"""Latency and peak RSS of `mochi next`, and of the default path before and after it.

Private stores and synthetic replies only. Each round runs every case once, in an
order rotated per round. Peak RSS is the kernel's per-process maximum (`wait4`),
the quantity the CLI telemetry reports in whole MB (`tools/health/telemetry`).

Usage: tools/next_action_bench.py --before OLD_MOCHI [--after BIN] [--rounds 21]
Prints one JSON object: medians and the raw samples.
"""
import argparse, json, os, statistics, subprocess as sp, sys, tempfile, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ENV = {k: v for k, v in os.environ.items() if not k.startswith("MOCHI_")}
ENV.update(MOCHI_TELEMETRY="0", MOCHI_AUTO_UPGRADE="0", MOCHI_DISK_FLOOR="0")
UNIT = 1 if sys.platform == "darwin" else 1024  # ru_maxrss: bytes on macOS, KiB on Linux


def measure(stages, cwd, source=None):
    """Run a pipeline. Wall ms, the largest peak RSS of a stage in KiB, and the output size."""
    with tempfile.TemporaryFile() as out:
        stdin = open(source, "rb") if source else sp.DEVNULL
        start = time.perf_counter()
        procs = []
        for i, cmd in enumerate(stages):
            last = i == len(stages) - 1
            p = sp.Popen(cmd, cwd=cwd, env=ENV, stdin=stdin, stdout=out if last else sp.PIPE)
            if stdin is not sp.DEVNULL:
                stdin.close()
            stdin = p.stdout
            procs.append(p)
        peaks = []
        for p in procs:
            _, status, usage = os.wait4(p.pid, 0)
            p.returncode = os.waitstatus_to_exitcode(status)
            assert p.returncode in (0, 3, 4), (p.args, p.returncode)
            peaks.append(usage.ru_maxrss * UNIT // 1024)
        ms = (time.perf_counter() - start) * 1000
        return ms, max(peaks), out.seek(0, 2)


def store(exe, root, landings):
    root.mkdir()
    run = lambda *a: sp.run([exe, *a], cwd=root, env=ENV, capture_output=True, timeout=120)
    seed = root.parent / "seed"
    seed.mkdir()
    for i in range(20):
        (seed / f"f{i}").write_text("".join(f"line {n}\n" for n in range(50)))
    assert run("init").returncode == 0 and run("snapshot", str(seed)).returncode == 0
    # every second landing read what the one before it changed, so half are flagged
    for i in range(landings // 2):
        for w in (f"a{i}", f"b{i}"):
            assert run("workspace", "new", w, "--base", "head").returncode == 0
        path = root / "ws" / f"a{i}" / f"f{i % 20}"
        path.write_text(path.read_text() + f"edit {i}\n")
        (root / "ws" / f"b{i}" / f"n{i}").write_text("new\n")
        (root / "ws" / f"b{i}" / ".mochi/reads").write_text(f"f{i % 20}\n")
        assert run("land", f"a{i}").returncode == 0
        assert run("land", f"b{i}").returncode == 3
    return root


def reply(path, items):
    """A `conflicts` reply: one open landing in ten, as long histories look."""
    rows = [{"id": f"L{i}", "kind": "landing", "change": i, "workspace": f"agent-{i}", "flags": ["stale"],
             "stale": [{"change": i - 1, "workspace": "other", "paths": [f"src/module{i}.py"]}],
             "open": i % 10 == 0, "resolved_by": None if i % 10 == 0 else i + 1,
             "open_by": ["stale"] if i % 10 == 0 else []} for i in range(1, items + 1)]
    path.write_text(json.dumps({"ok": True, "items": rows, "open": [r["id"] for r in rows if r["open"]],
                                "exit": 4}, separators=(",", ":")) + "\n")
    return path


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--before", required=True)
    ap.add_argument("--after", default=str(ROOT / "spec/.lake/build/bin/mochi"))
    ap.add_argument("--rounds", type=int, default=21)
    ap.add_argument("--landings", type=int, default=30)
    a = ap.parse_args()
    old, new = os.path.abspath(a.before), os.path.abspath(a.after)
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        st = store(old, tmp / "store", a.landings)
        cases = {}
        for name, args in (("version", ["version"]), ("conflicts", ["conflicts", "--json"]),
                           ("status", ["workspace", "status", "b0", "--json"])):
            cases[f"{name} before"] = ([[old, *args]], st, None)
            cases[f"{name} after"] = ([[new, *args]], st, None)
        cases["conflicts | next"] = ([[new, "conflicts", "--json"], [new, "next"]], st, None)
        for n in (10, 1000, 10000):
            f = reply(tmp / f"r{n}", n)
            cases[f"next, {n} items, {f.stat().st_size} bytes in"] = ([[new, "next"]], tmp, f)
        names = list(cases)
        samples = {k: [] for k in names}
        for r in range(a.rounds + 1):
            for k in names[r % len(names):] + names[:r % len(names)]:
                got = measure(*cases[k])
                if r:  # the first round warms the page cache
                    samples[k].append(got)
    table = {k: {"ms": round(statistics.median(x[0] for x in v), 2), "min_ms": round(min(x[0] for x in v), 2),
                 "peak_kib": statistics.median(x[1] for x in v), "bytes_out": v[0][2]} for k, v in samples.items()}
    print(json.dumps({"rounds": a.rounds, "load": os.getloadavg(), "medians": table,
                      "samples": {k: [[round(x[0], 2), x[1]] for x in v] for k, v in samples.items()}}))


if __name__ == "__main__":
    main()
