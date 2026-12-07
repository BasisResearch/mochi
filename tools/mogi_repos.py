#!/usr/bin/env python3
"""Run `mogi import --check` over every git repository under a directory.

Evidence for put_get_commit on real history: each line of mogi's report says
whether exporting the imported Mochi tree gave back git's tree hash and
git's object bytes. Usage:

    tools/mogi_repos.py [--history | -n N] [--timeout S] [ROOT ...]

ROOT defaults to ~/Documents/code. Prints one summary line per repository
and a total; exits non-zero if any commit failed for a reason other than a
tree the import refuses (non-UTF-8 name, non-canonical tree), which are
listed separately.
"""
import os, subprocess, sys, time

here = os.path.dirname(os.path.abspath(__file__))
mogi = os.path.join(here, "..", "spec", ".lake", "build", "bin", "mogi")

args = sys.argv[1:]
mode, timeout, roots = ["-n", "1"], 600, []
while args:
    a = args.pop(0)
    if a == "--history": mode = ["--history"]
    elif a == "-n": mode = ["-n", args.pop(0)]
    elif a == "--timeout": timeout = int(args.pop(0))
    else: roots.append(os.path.expanduser(a))
if not roots: roots = [os.path.expanduser("~/Documents/code")]

repos = []
for root in roots:
    if os.path.exists(os.path.join(root, ".git")):
        repos.append(root); continue
    for d in sorted(os.listdir(root)):
        p = os.path.join(root, d)
        if os.path.isdir(p) and os.path.exists(os.path.join(p, ".git")):
            repos.append(p)

T0 = time.time()
tot = {"repos": 0, "commits": 0, "ok": 0, "refused": 0, "failed": 0, "skipped": 0}
bad = []
for r in repos:
    t0 = time.time()
    try:
        out = subprocess.run([mogi, "import", "--check"] + mode + [r], capture_output=True,
                             text=True, errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired:
        print(f"{r}: timeout"); tot["skipped"] += 1; continue
    lines = out.stdout.splitlines()
    if not lines or "commits" not in lines[-1]:
        msg = (out.stderr.strip().splitlines() or ["no output"])[-1]
        print(f"{r}: skipped ({msg})"); tot["skipped"] += 1; continue
    ok = sum("export ok" in l for l in lines)
    refused = sum(("not UTF-8" in l or "not canonical" in l) for l in lines)
    failed = len(lines) - 1 - ok - refused
    tot["repos"] += 1; tot["commits"] += len(lines) - 1
    tot["ok"] += ok; tot["refused"] += refused; tot["failed"] += failed
    if failed: bad += [f"{r}: {l}" for l in lines[:-1] if "export ok" not in l]
    print(f"{r}: {ok} ok, {refused} refused, {failed} failed ({time.time()-t0:.1f}s)", flush=True)

tot["seconds"] = round(time.time() - T0)
print(tot)
for b in bad[:50]: print("FAIL", b)
sys.exit(1 if tot["failed"] else 0)
