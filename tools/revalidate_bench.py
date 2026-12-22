#!/usr/bin/env python3
"""Rerun every check after a refresh, or only those `revalidate.py run` selects: wall time, CPU time
and peak RSS.

    python3 -B tools/revalidate_bench.py [--pairs 5] [--out samples.json]

The checks are seven of this repository's own brute-force testers, in a private copy of its
`tools`, `docs`, `coord` and `spec` (without `.lake`), so the tree walked has its real size. Each case makes one edit such as a stale landing brings in. Pairs alternate
which side runs first. Reads come from `revalidate_sim`, whose cost counts against
`selected` only. Peak RSS is the largest single process: the checks, and for `selected`
revalidate.py too. No network, no Lake.
"""
import argparse
import json
import os
from pathlib import Path
import resource
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

TOOLS = Path(__file__).resolve().parent
sys.path.insert(0, str(TOOLS))
import revalidate as R  # noqa: E402

CHECKS = {"graph_reads": ["graph_reads_check.py", "1", "2000"], "land": ["land_check.py", "0", "60"],
          "store": ["store_check.py", "0", "30"], "tomb": ["tomb_check.py", "0", "300"],
          "nd": ["nd_stress.py", "0", "60"], "decl_stale": ["decl_stale_check.py", "0", "1500"],
          "read_slice": ["read_slice_check.py", "2"]}


def append(path, text):
    with open(path, "a") as out:
        out.write(text)


CASES = {"unrelated file": lambda ws: append(ws / "docs/note.md", "more\n"),
         "one check's script": lambda ws: append(ws / "tools/land_check.py", "# edit\n"),
         "helper of three": lambda ws: append(ws / "tools/nd_stress.py", "# edit\n"),
         "file added (all run)": lambda ws: append(ws / f"docs/new-{time.monotonic_ns()}.md", "new\n")}


def cpu_ms():
    used = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (used.ru_utime + used.ru_stime) * 1000


def everything(ws, suite):
    started = time.monotonic_ns()
    results = [R.execute(str(ws), check)[0] for check in suite]
    return (time.monotonic_ns() - started) / 1e6, max(r["peak_mb"] for r in results), results


def selected(ws, suite_file, log, env):
    started = time.monotonic_ns()
    child = subprocess.Popen([sys.executable, "-B", str(TOOLS / "revalidate.py"), "run", str(ws), "--suite",
                              str(suite_file), "--refresh", "none", "--log", str(log)],
                             env=env, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    out = json.loads(child.stdout.read())
    _, status, usage = os.wait4(child.pid, 0)        # its own peak, and its children's
    child.returncode = os.waitstatus_to_exitcode(status)
    elapsed = (time.monotonic_ns() - started) / 1e6
    peak = max([usage.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)] +
               [r["peak_mb"] for r in out["runs"]])
    return elapsed, peak, out


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--pairs", type=int, default=5)
    parser.add_argument("--out", type=Path)
    options = parser.parse_args()
    samples = []
    with tempfile.TemporaryDirectory(prefix="revalidate-bench-") as temporary:
        top = Path(temporary).resolve()
        ws, log, suite_file = top / "ws", top / "log", top / "suite.json"
        (ws / ".mochi").mkdir(parents=True)
        for name in ("tools", "docs", "coord", "spec"):
            shutil.copytree(TOOLS.parent / name, ws / name, symlinks=True,
                            ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        log.write_bytes(R.CAPTURE_HEADER)
        sim = {"PYTHONPATH": str(TOOLS / "revalidate_sim"), "REVALIDATE_SIM_LOG": str(log),
               "REVALIDATE_SIM_ROOT": str(ws)}
        suite = [dict(name=n, argv=[sys.executable, "tools/" + a[0], *a[1:]], env=sim, hermetic=True)
                 for n, a in CHECKS.items()]
        plain = [dict(check, env={}) for check in suite]
        suite_file.write_text(json.dumps({"checks": suite}))
        env = {**os.environ, **sim}
        append(ws / "docs/note.md", "note\n")
        time.sleep(0.2)
        sys.stderr = open(os.devnull, "w")           # the checks' own output
        first = selected(ws, suite_file, log, env)
        if any(r["exit"] != 0 or r["evidence"] != "recorded" for r in first[2]["runs"]):
            sys.exit(f"the checks do not all pass with evidence: {first[2]}")
        for pair in range(options.pairs):
            for case, edit in CASES.items():
                edit(ws)
                time.sleep(0.2)
                sides = {}
                for side in ("all", "selected") if pair % 2 else ("selected", "all"):
                    before = cpu_ms()
                    sides[side] = everything(ws, plain) if side == "all" else selected(ws, suite_file, log, env)
                    sides[side] += (cpu_ms() - before,)
                out = sides["selected"][2]
                if any(r["exit"] != 0 for r in sides["all"][2] + out["runs"]):
                    sys.exit(f"a check failed in {case}")
                samples.append(dict(case=case, pair=pair, rerun=[r["name"] for r in out["rerun"]],
                                    all_ms=sides["all"][0], selected_ms=sides["selected"][0],
                                    all_cpu=sides["all"][3], selected_cpu=sides["selected"][3],
                                    all_mb=sides["all"][1], selected_mb=sides["selected"][1]))
    print(f"| Case | Checks run of {len(CHECKS)} | Median ms, all → selected | Max ms | Median CPU ms | Peak MiB |")
    print("| --- | ---: | ---: | ---: | ---: | ---: |")
    for case in CASES:
        rows = [s for s in samples if s["case"] == case]
        both = lambda f, k: " → ".join(f"{f(r[side + k] for r in rows):,.0f}" for side in ("all", "selected"))
        print(f"| {case} | {len(rows[0]['rerun'])} | {both(statistics.median, '_ms')} | {both(max, '_ms')} | {both(statistics.median, '_cpu')} | {both(max, '_mb')} |")
    if options.out:
        options.out.write_text(json.dumps(samples, indent=1) + "\n")


if __name__ == "__main__":
    main()
