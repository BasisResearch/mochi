#!/usr/bin/env python3
"""Evidence for importHistory_view: import a git history into a fresh Mochi
repository with `mogi import --mochi`, then check every change against git.

For change N (the N-th commit along first parents, oldest first), the file
list of `mochi show --at N` must be exactly `git ls-tree -r` of that commit
without gitlinks, and `mochi show --at N PATH` must print the blob's bytes:
for every file with --full, otherwise for the files the commit changed and
for every file of the last change (each `mochi show` reloads the store).

Usage: tools/mogi_mochi_check.py [-n N] [--full] [--window K] [--random K] [GIT-DIR ...]
  --random K   also check K randomly generated repositories (renames,
               deletions, binary files, nested directories, merges).
"""
import json, os, random, subprocess, sys, tempfile, time

here = os.path.dirname(os.path.abspath(__file__))
bins = os.environ.get("MOGI_BIN_DIR") or os.path.join(here, "..", "spec", ".lake", "build", "bin")
MOGI, MOCHI = os.path.join(bins, "mogi"), os.path.join(bins, "mochi")

def run(cmd, cwd=None, inp=None, check=True):
    r = subprocess.run(cmd, cwd=cwd, input=inp, capture_output=True)
    if check and r.returncode:
        raise RuntimeError(f"{cmd}: {r.stderr.decode(errors='replace')}")
    return r.stdout

def check_repo(git, n):
    commits = run(["git", "-C", git, "rev-list", "--first-parent", f"--max-count={n}", "HEAD"]).split()
    commits = [c.decode() for c in reversed(commits)]
    with tempfile.TemporaryDirectory() as m:
        t0 = time.time()
        r = subprocess.run([MOGI, "import", "--mochi", "--window", str(WINDOW), "-n", str(n), git], cwd=m,
                           capture_output=True)
        dt = time.time() - t0
        if r.returncode:
            return f"import failed: {r.stderr.decode(errors='replace').strip()}", 0, dt
        bad = 0
        prev = {}
        # Change N is the N-th first-parent commit (a fresh store, landed in order); its agent is
        # the author's name and its intent "<subject> (git <12-hex>)", or "git" and "git <hash>" when missing (C22, C22-D).
        rows = json.loads(run([MOCHI, "forge", "changes"], cwd=m))["changes"]
        if [r["id"] for r in rows] != list(range(1, len(commits) + 1)):
            return f"imported {len(rows)} changes, expected the {len(commits)} first-parent commits", 0, dt
        for r, c in zip(rows, commits):
            an, s = run(["git", "-C", git, "log", "-1", "--format=%an%x00%B", c]).decode(errors="replace").split("\0", 1)
            subj = s.split("\n", 1)[0].strip()
            want = (an.strip() or "git", f"{subj} (git {c[:12]})" if subj else f"git {c}")
            if (r["agent"], r["intent"]) != want:
                bad += 1; print(f"  change {r['id']} ({c[:10]}): label {(r['agent'], r['intent'])}, git says {want}")
        for i, c in enumerate(commits, 1):
            want = {}
            for line in run(["git", "-C", git, "ls-tree", "-r", "-z", c]).split(b"\0"):
                if not line: continue
                meta, path = line.split(b"\t", 1)
                mode, typ, obj = meta.split()
                if typ == b"blob": want[path.decode()] = obj.decode()
            listing = run([MOCHI, "show", "--at", str(i)], cwd=m).decode().splitlines()
            got = sorted(l for l in listing if l)
            if got != sorted(want):
                miss, extra = sorted(set(want) - set(got)), sorted(set(got) - set(want))
                bad += 1; print(f"  change {i} ({c[:10]}): file lists differ: missing {len(miss)} {miss[:3]}, "
                                f"extra {len(extra)} {extra[:3]}"); continue
            for p, obj in want.items():
                if not FULL and i < len(commits) and prev.get(p) == obj: continue
                if run([MOCHI, "show", "--at", str(i), p], cwd=m) != run(["git", "-C", git, "cat-file", "blob", obj]):
                    bad += 1; print(f"  change {i} ({c[:10]}): {p} differs"); break
            prev = want
            if VERBOSE: print(f"  change {i}/{len(commits)} checked ({time.time() - t0:.0f}s)", flush=True)
        return None, bad, dt, len(commits)

def random_repo(path, rng, ncommits):
    run(["git", "init", "-q", path]); run(["git", "-C", path, "config", "user.email", "t@x"])
    run(["git", "-C", path, "config", "user.name", "T"])
    files = {}
    def write(p, data):
        full = os.path.join(path, p); os.makedirs(os.path.dirname(full), exist_ok=True)
        open(full, "wb").write(data); files[p] = data
    for k in range(ncommits):
        for _ in range(rng.randrange(1, 4)):
            op = rng.random()
            if op < 0.5 or not files:
                p = "/".join(rng.choice(["a", "b", "src", "d e", "é"]) for _ in range(rng.randrange(0, 3))) + \
                    ("/" if rng.random() < 0.6 else "") + rng.choice(["x.txt", "y", "z.bin", "README"])
                p = p.lstrip("/")
                if any(q.startswith(p + "/") or p.startswith(q + "/") for q in files): continue
                lines = [bytes(rng.choice(b"abc \t") for _ in range(rng.randrange(0, 8))) for _ in range(rng.randrange(0, 6))]
                data = b"\n".join(lines) + (b"\n" if rng.random() < 0.7 else b"")
                if p.endswith(".bin"): data = bytes(rng.randrange(256) for _ in range(rng.randrange(0, 40)))
                write(p, data)
            elif op < 0.75:
                p = rng.choice(list(files)); os.remove(os.path.join(path, p)); del files[p]
            else:
                p = rng.choice(list(files)); q = p + ".moved"
                if any(r.startswith(q + "/") for r in files): continue
                os.rename(os.path.join(path, p), os.path.join(path, q)); files[q] = files.pop(p)
        run(["git", "-C", path, "add", "-A"])
        run(["git", "-C", path, "commit", "-q", "--allow-empty", "-m", f"c{k}"])

args = sys.argv[1:]; n = 20; nrand = 0; repos = []; FULL = False; VERBOSE = False; WINDOW = 256
while args:
    a = args.pop(0)
    if a == "-n": n = int(args.pop(0))
    elif a == "--random": nrand = int(args.pop(0))
    elif a == "--full": FULL = True
    elif a == "-v": VERBOSE = True
    elif a == "--window": WINDOW = int(args.pop(0))
    else: repos.append(os.path.expanduser(a))

total = {"repos": 0, "changes": 0, "mismatches": 0, "failed": 0}
with tempfile.TemporaryDirectory() as tmp:
    rng = random.Random(1805)
    for k in range(nrand):
        p = os.path.join(tmp, f"r{k}"); random_repo(p, rng, rng.randrange(1, 10)); repos.append(p)
    for g in repos:
        if subprocess.run(["git", "-C", g, "rev-parse", "HEAD"], capture_output=True).returncode:
            print(f"{g}: not a git repository with commits, skipped"); continue
        res = check_repo(g, n)
        err, bad, dt = res[0], res[1], res[2]
        total["repos"] += 1
        if err: total["failed"] += 1; print(f"{g}: {err}"); continue
        total["changes"] += res[3]; total["mismatches"] += bad
        print(f"{os.path.basename(g)}: {res[3]} changes, {bad} mismatches ({dt:.1f}s import)", flush=True)
print(total)
sys.exit(1 if total["mismatches"] or total["failed"] else 0)
