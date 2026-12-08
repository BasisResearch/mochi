#!/usr/bin/env python3
"""Run the full-history sweep (tools/mogi_mochi_sweep.py) on another machine.

The heavy work (importing and checking) runs on HOST; this machine only ships
each repository's HEAD history as a git bundle, smallest history first, one
at a time, and deletes it on HOST after its check, so HOST needs disk for one
repository. Results accumulate in HOST:~/mogi-sweep/results.txt; a restarted
driver skips repositories already listed there.

Usage: tools/mogi_remote_sweep.py HOST [--memcap-gb G] [ROOT ...]
HOST must have ~/mogi-sweep/mochi-mogi (this repo, built) and python3.
"""
import os, shlex, subprocess, sys, tempfile

args = sys.argv[1:]
host = args.pop(0); memcap = "8"; roots = []
while args:
    a = args.pop(0)
    if a == "--memcap-gb": memcap = args.pop(0)
    else: roots.append(os.path.expanduser(a))
if not roots: roots = [os.path.expanduser("~/Documents/code")]
ENV = "export PATH=$HOME/.elan/bin:/opt/homebrew/bin:$PATH;"
W = "~/mogi-sweep"

def remote(cmd, **kw):
    return subprocess.run(["ssh", host, ENV + cmd], capture_output=True, text=True, **kw)

def commits(g):
    r = subprocess.run(["git", "-C", g, "rev-list", "--first-parent", "--count", "HEAD"],
                       capture_output=True, text=True)
    return int(r.stdout.strip()) if r.returncode == 0 else 0

repos = [os.path.join(r, d) for r in roots for d in sorted(os.listdir(r))
         if os.path.isdir(os.path.join(r, d)) and os.path.exists(os.path.join(r, d, ".git"))]
repos.sort(key=commits)
done = set(l.split("\t")[0] for l in remote(f"cat {W}/results.txt 2>/dev/null").stdout.splitlines() if l)
print(f"{len(repos)} repositories, {len(done)} already done", flush=True)
for g in repos:
    name = os.path.basename(g)
    if name in done: continue
    n = commits(g)
    if n == 0:
        remote(f"printf '%s\\t%s\\n' {shlex.quote(name)} 'no commits' >> {W}/results.txt"); continue
    with tempfile.TemporaryDirectory() as t:
        b = os.path.join(t, "cur.bundle")
        r = subprocess.run(["git", "-C", g, "bundle", "create", b, "HEAD"], capture_output=True, text=True)
        if r.returncode:
            remote(f"printf '%s\\t%s\\n' {shlex.quote(name)} 'bundle failed' >> {W}/results.txt"); continue
        size = os.path.getsize(b)
        if subprocess.run(["scp", "-q", b, f"{host}:mogi-sweep/cur.bundle"]).returncode:
            print(f"{name}: copy failed, stopping", flush=True); sys.exit(1)
    out = remote(f"cd {W} && rm -rf r && mkdir r && git clone -q --no-checkout cur.bundle r/{shlex.quote(name)} && "
                 f"MOGI_BIN_DIR=$HOME/mogi-sweep/mochi-mogi/spec/.lake/build/bin python3 -u "
                 f"mochi-mogi/tools/mogi_mochi_sweep.py --timeout 0 --memcap-gb {memcap} {W}/r; "
                 f"rm -rf r cur.bundle").stdout
    line = next((l for l in out.splitlines() if l.startswith("/") and name in l), out.strip()[-300:])
    res = line.split(": ", 1)[1] if ": " in line else line
    remote(f"printf '%s\\t%s\\t%s\\n' {shlex.quote(name)} {size} {shlex.quote(res)} >> {W}/results.txt")
    detail = [l for l in out.splitlines() if l.startswith("  ")]
    if detail:  # what differs (tools/mogi_mochi_sweep.py), one block per repository
        remote(f"cat >> {W}/details.txt", input="".join(f"{name}\t{l.strip()}\n" for l in detail))
    print(f"{name} ({n} commits, bundle {size / 2**20:.1f} MB): {res}", flush=True)
print("DONE", flush=True)
