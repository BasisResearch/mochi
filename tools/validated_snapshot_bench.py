#!/usr/bin/env python3
"""Latency and peak RSS of validated selection against the existing checkouts.

    python3 tools/validated_snapshot_bench.py --out bench.json [--files 1000 --changes 20 --rounds 7]

On one private synthetic store, each round checks out, in rotating order:
  head      workspace new --base head      the default path, which this feature leaves alone
  numbered  workspace new --base N         before: the same change N with no evidence checked
  selected  validated_snapshot.py select   after: finds N and verifies its evidence and files
Peak RSS is the largest single process in the command's tree (getrusage), so
`selected` covers both Python and the mochi processes it starts.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import validated_snapshot as vs
from validated_snapshot_test import box_row
from fuzz.checked_genesis import genesis

TOOL = Path(vs.__file__).resolve()


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--mochi", type=Path, default=TOOL.parent.parent / "spec/.lake/build/bin/mochi")
    parser.add_argument("--files", type=int, default=1000)
    parser.add_argument("--changes", type=int, default=20, help="landings after the first snapshot")
    parser.add_argument("--lag", type=int, default=5, help="how far behind head the validated change is")
    parser.add_argument("--rounds", type=int, default=7)
    parser.add_argument("--out", type=Path, required=True)
    opts = parser.parse_args()
    if min(opts.files, opts.changes, opts.rounds) < 1 or not 0 <= opts.lag <= opts.changes:
        parser.error("files, changes and rounds must be positive, and lag between 0 and changes")
    mochi = opts.mochi.resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="validated-bench-") as temp:
        root = Path(temp).resolve() / "store"
        env = dict(HOME=str(root), PATH=vs.default_search_path() + os.pathsep + str(Path(sys.executable).parent), MOCHI_CACHE=str(root / "cache"), MOCHI_DISK_FLOOR="0",
                   MOCHI_AUTO_UPGRADE="0", NO_PROXY="*")

        def cli(*args):
            return subprocess.run([str(mochi), *args], cwd=root, env=env, check=True,
                                  stdout=subprocess.PIPE).stdout

        for i in range(opts.files):
            path = root.parent / "src" / f"d{i % 50}" / f"f{i}"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("".join(f"file {i} line {k}\n" for k in range(40)))
        env.update(genesis(mochi, mochi.with_name("mochid"), root, root.parent / "src"))
        cli("workspace", "new", "writer", "--base", "head")
        for i in range(opts.changes + 1):
            (root / "ws/writer/d0/f0").write_text(f"revision {i}\n")
            cli("land", "--intent", f"revision {i}", "writer")
        landed = sorted(vs.landed_rows(cli("log", "--json")))
        n = landed[-1 - opts.lag]
        policy, evidence = root / "policy.json", root / "evidence"
        policy.write_text(json.dumps(dict(format=1, checks=[
            dict(name="present", argv=["/bin/sh", "-c", "test -f d0/f0"], timeout_sec=60)])))
        history = root / "box.json"
        history.write_text(json.dumps([box_row(vs.landed_rows(cli("log", "--json")), n)]))
        common = ["--box-history", str(history), "--policy", str(policy), "--evidence", str(evidence), "--mochi", str(mochi)]
        subprocess.run([sys.executable, str(TOOL), "check", str(n), *common], cwd=root, env=env, check=True,
                       stdout=subprocess.DEVNULL)
        cases = {"head": lambda w: [str(mochi), "workspace", "new", w, "--base", "head"],
                 "numbered": lambda w: [str(mochi), "workspace", "new", w, "--base", str(n)],
                 "selected": lambda w: [sys.executable, str(TOOL), "select", w, *common]}
        expected = {"head": landed[-1], "numbered": n, "selected": n}
        samples = {name: [] for name in cases}
        order = list(cases)
        for r in range(-1, opts.rounds):  # round -1 warms the file cache and is dropped
            for name in order[r % 3:] + order[:r % 3]:
                workspace = f"{name}-{r + 1}"
                result = vs.measured(cases[name](workspace), 600, cwd=root, env=env, stdout=subprocess.DEVNULL)
                if result["exit"] != 0:
                    raise SystemExit(f"{name} failed: {result}")
                marker = (root / "ws" / workspace / ".mochi/base").read_text().split()
                if marker != [str(expected[name])]:
                    raise SystemExit(f"{name} checked out {marker}, expected {expected[name]}")
                cli("workspace", "rm", workspace, "--discard-unlanded")
                if r >= 0:
                    samples[name].append(result)
        report = dict(platform=platform.platform(), python=platform.python_version(), cpus=os.cpu_count(),
                      mochi_sha256=vs.file_sha(mochi), files=opts.files, changes=len(landed), lag=opts.lag,
                      rounds=opts.rounds, samples=samples, summary={})
        for name, runs in samples.items():
            ms = [x["elapsed_ms"] for x in runs]
            report["summary"][name] = dict(median_ms=statistics.median(ms), min_ms=min(ms), max_ms=max(ms),
                                           peak_rss_mb=round(max(x["peak_rss_bytes"] for x in runs) / 2**20, 1))
        opts.out.write_text(json.dumps(report, indent=1) + "\n")
        print(json.dumps(report["summary"], indent=1))


if __name__ == "__main__":
    main()
