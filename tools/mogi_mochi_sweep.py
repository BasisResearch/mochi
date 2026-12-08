#!/usr/bin/env python3
"""Full-history sweep: import every repository under ROOT into a fresh Mochi
repository with `mogi import --mochi --history` (every first-parent commit),
then check the last change against git: the file list of `mochi show` must
be `git ls-tree -r HEAD` without gitlinks, and `mochi show PATH` must print
the blob for up to K files (all files when there are at most K).

Each repository's Mochi store lives in a temporary directory that is deleted right
after its check, also when the sweep is interrupted.

Usage: tools/mogi_mochi_sweep.py [--timeout S] [-k K] [--min C] [--max C] [ROOT ...]
  --timeout 0   no timeout
  --min/--max   only repositories with this many first-parent commits
  --memcap-gb G stop an import whose physical footprint (incl. swap) passes G GB (reported);
                imports are also stopped when free disk drops under 3 GB
Each import runs under /usr/bin/time (-l on macOS, -v on Linux); the peak resident memory is reported.
"""
import os, random, shutil, signal, subprocess, sys, tempfile, time

# A killed sweep must not leave stores behind: turn SIGTERM/SIGHUP into an exit so
# every `finally` below runs.
for _sig in (signal.SIGTERM, signal.SIGHUP):
    signal.signal(_sig, lambda *_: sys.exit(130))

here = os.path.dirname(os.path.abspath(__file__))
bins = os.environ.get("MOGI_BIN_DIR") or os.path.join(here, "..", "spec", ".lake", "build", "bin")
MOGI, MOCHI = os.path.join(bins, "mogi"), os.path.join(bins, "mochi")

args = sys.argv[1:]; timeout = 1800; K = 50; roots = []; cmin = 0; cmax = 10 ** 9; memcap = 0
while args:
    a = args.pop(0)
    if a == "--timeout": timeout = int(args.pop(0))
    elif a == "-k": K = int(args.pop(0))
    elif a == "--min": cmin = int(args.pop(0))
    elif a == "--memcap-gb": memcap = int(args.pop(0)) * 2 ** 30
    elif a == "--max": cmax = int(args.pop(0))
    else: roots.append(os.path.expanduser(a))
if not roots: roots = [os.path.expanduser("~/Documents/code")]
repos = []
for root in roots:
    for d in sorted(os.listdir(root)):
        p = os.path.join(root, d)
        if os.path.isdir(p) and os.path.exists(os.path.join(p, ".git")):
            repos.append(p)

tot = {"repos": 0, "commits": 0, "ok": 0, "mismatch": 0, "failed": 0, "timeout": 0, "empty": 0}
LINUX = sys.platform.startswith("linux")
def footprint(pid):
    """Physical footprint in bytes, counting swapped and compressed memory
    (`ps` RSS does not, so a process mostly in swap looks small)."""
    if LINUX:  # resident plus swapped, from /proc
        try:
            st = dict(l.split(":", 1) for l in open(f"/proc/{pid}/status") if ":" in l)
            return sum(int(st.get(k, "0 kB").split()[0]) for k in ("VmRSS", "VmSwap")) * 1024
        except (OSError, ValueError): return 0
    out = subprocess.run(["top", "-l", "1", "-pid", str(pid), "-stats", "mem"], capture_output=True,
                         text=True).stdout.split()
    if not out: return 0
    v = out[-1].rstrip("+-")
    mult = {"B": 1, "K": 2**10, "M": 2**20, "G": 2**30, "T": 2**40}
    try: return int(float(v[:-1]) * mult[v[-1]]) if v[-1] in mult else int(v)
    except ValueError: return 0

def commits_of(g):
    r = subprocess.run(["git", "-C", g, "rev-list", "--first-parent", "--count", "HEAD"], capture_output=True, text=True)
    return int(r.stdout.strip()) if r.returncode == 0 else 0
repos.sort(key=commits_of)  # smallest histories first, so one giant does not hold up the rest
T0 = time.time(); rng = random.Random(1805)
for g in repos:
    if subprocess.run(["git", "-C", g, "rev-parse", "HEAD"], capture_output=True).returncode:
        tot["empty"] += 1; print(f"{g}: no commits", flush=True); continue
    n = int(subprocess.run(["git", "-C", g, "rev-list", "--first-parent", "--count", "HEAD"],
                           capture_output=True, text=True).stdout.strip())
    if not (cmin <= n <= cmax): continue
    m = tempfile.mkdtemp(prefix="mogi-sweep-")
    p = None
    try:
        t0 = time.time()
        p = subprocess.Popen(["/usr/bin/time", "-v" if LINUX else "-l", MOGI, "import", "--mochi", "--history", g], cwd=m,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, errors="replace")
        peak, killed = 0, None
        while p.poll() is None:
            time.sleep(2)
            kids = subprocess.run(["pgrep", "-P", str(p.pid)], capture_output=True, text=True).stdout.split()
            rss = sum(footprint(k) for k in kids)
            peak = max(peak, rss)
            if memcap and rss > memcap: killed = "memory"; p.kill()
            elif shutil.disk_usage("/").free < 3 * 2**30: killed = "free-disk (under 3 GB)"; p.kill()
            elif timeout and time.time() - t0 > timeout: killed = "timeout"; p.kill()
        so, se = p.communicate()
        if killed:
            tot["timeout"] += 1
            print(f"{g}: stopped by the {killed} cap after {time.time() - t0:.0f}s ({n} commits, "
                  f"{peak / 2**30:.1f} GB peak)", flush=True); continue
        r = subprocess.CompletedProcess(p.args, p.returncode, so, se)
        dt = time.time() - t0
        rss = (next((int(l.split()[-1]) * 1024 for l in r.stderr.splitlines() if "Maximum resident set size" in l), 0) if LINUX
               else next((int(l.split()[0]) for l in r.stderr.splitlines() if "maximum resident set size" in l), 0))
        r.stderr = "\n".join(l for l in r.stderr.splitlines() if not l.startswith((" ", "\t")) and "real" not in l)
        tot["repos"] += 1
        if r.returncode:
            tot["failed"] += 1; print(f"{g}: FAILED ({n} commits): {r.stderr.strip()[:300]}", flush=True); continue
        tot["commits"] += n
        want, modes = {}, {}
        for line in subprocess.run(["git", "-C", g, "ls-tree", "-r", "-z", "HEAD"], capture_output=True).stdout.split(b"\0"):
            if not line: continue
            meta, path = line.split(b"\t", 1)
            mode, typ, obj = meta.split()
            if typ == b"blob":
                k = path.decode(errors="replace"); want[k] = obj.decode(); modes[k] = mode.decode()
        sh = subprocess.run([MOCHI, "show"], cwd=m, capture_output=True)
        listing = sh.stdout.decode(errors="replace").splitlines()
        why = []
        if sh.returncode:
            why.append(f"`mochi show` exited {sh.returncode}: {sh.stderr.decode(errors='replace').strip()[:200]}")
        got = set(l for l in listing if l)
        missing, extra = sorted(set(want) - got), sorted(got - set(want))
        def kinds(ps): return " ".join(f"{k}={v}" for k, v in sorted(
            __import__("collections").Counter(modes.get(q, "?") for q in ps).items()))
        if missing: why.append(f"missing {len(missing)} [{kinds(missing)}]: " + ", ".join(map(repr, missing[:5])))
        if extra: why.append(f"extra {len(extra)}: " + ", ".join(map(repr, extra[:5])))
        sample = list(want) if len(want) <= K else rng.sample(list(want), K)
        ndiff = 0
        for f in sample:
            if f not in got: continue
            r2 = subprocess.run([MOCHI, "show", f], cwd=m, capture_output=True)
            exp = subprocess.run(["git", "-C", g, "cat-file", "blob", want[f]], capture_output=True).stdout
            if r2.stdout != exp:
                ndiff += 1
                if ndiff <= 3:
                    i = next((j for j in range(min(len(r2.stdout), len(exp))) if r2.stdout[j] != exp[j]),
                             min(len(r2.stdout), len(exp)))
                    why.append(f"bytes differ {f!r} (mode {modes[f]}): got {len(r2.stdout)} B, want {len(exp)} B, "
                               f"first difference at byte {i}; exit {r2.returncode}")
        if ndiff > 3: why.append(f"... {ndiff} of {len(sample)} sampled files differ")
        bad = bool(why)
        for w in why: print(f"  {w}", flush=True)
        if bad: tot["mismatch"] += 1
        else: tot["ok"] += 1
        print(f"{g}: {n} commits, {len(want)} files at HEAD, {'MISMATCH' if bad else 'ok'} ({dt:.1f}s, {rss / 2**20:.0f} MB peak)", flush=True)
    finally:
        if p is not None and p.poll() is None: p.kill()
        shutil.rmtree(m, ignore_errors=True)
tot["seconds"] = round(time.time() - T0)
print(tot)
sys.exit(1 if tot["mismatch"] or tot["failed"] else 0)
