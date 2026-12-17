#!/usr/bin/env python3
"""Property-based tester of `mogi import` on random git histories.

`mogi` is the other way bytes get into a Mochi store, so it gets the same
treatment as the CLI: random histories with the awkward cases (empty files,
deletions, renames, binary, unicode and long names, merges, a file and a
directory swapping places), then three properties.

  M1 round-trip   `mogi import --check` exports every Mochi tree back to git
                  objects and compares hashes; it must agree.
  M2 store-loads  `mogi import --mochi` leaves a store `mochi log` can read, with
                  one change per commit along first parents.
  M3 tree-equal   `mochi show PATH` in that store is byte-for-byte the file in
                  `git show HEAD:PATH`, for every path, and no path is extra or
                  missing.

Every mogi and mochi step runs under
  systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0

Usage:
  mogifuzz.py --seed N [--commits K] [--window W]
  mogifuzz.py sweep --from A --to B [--commits K] [--keep-going]
"""

from __future__ import annotations

import argparse
import json
import os
import random
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCOPE = ["systemd-run", "--user", "--scope",
         "-p", "MemoryMax=4G", "-p", "MemorySwapMax=0", "--quiet", "--"]

NAMES = ["a.txt", "b.txt", "dir/c.txt", "dir/sub/d.txt", "README.md", "bin.dat",
         "empty.txt", "héllo.txt", "日本語/ファイル.txt", "emoji-🎲.txt",
         "with space.txt", "x~F1.txt", "L" * 180 + ".txt", "swap"]


def run(argv, cwd, env=None, timeout=600):
    p = subprocess.run(SCOPE + [str(a) for a in argv], cwd=str(cwd),
                       capture_output=True, timeout=timeout, env=env)
    return (p.returncode,
            p.stdout.decode("utf8", "surrogateescape"),
            p.stderr.decode("utf8", "surrogateescape"))


def git(args, cwd, env):
    p = subprocess.run(["git"] + [str(a) for a in args], cwd=str(cwd),
                       capture_output=True, env=env)
    return (p.returncode,
            p.stdout.decode("utf8", "surrogateescape"),
            p.stderr.decode("utf8", "surrogateescape"))


class Fail(Exception):
    def __init__(self, prop, detail, extra=None):
        super().__init__(f"[{prop}] {detail}")
        self.prop, self.detail, self.extra = prop, detail, extra or {}


def make_history(root: Path, rng: random.Random, commits: int, env) -> list[str]:
    """A random git history. Returns the log of what it did, for the trace."""
    root.mkdir(parents=True, exist_ok=True)
    git(["init", "-q", "-b", "main"], root, env)
    git(["config", "user.email", "fuzz@example.invalid"], root, env)
    git(["config", "user.name", "mogifuzz"], root, env)
    story = []
    live: set[str] = set()
    for i in range(commits):
        acts = []
        for _ in range(rng.randint(1, 3)):
            kind = rng.choices(
                ["write", "append", "delete", "rename", "empty", "binary",
                 "file_to_dir", "dir_to_file"],
                [30, 20, 10, 10, 8, 8, 7, 7])[0]
            name = rng.choice(NAMES)
            f = root / name
            if kind in ("write", "append", "empty", "binary"):
                f.parent.mkdir(parents=True, exist_ok=True)
                if f.is_dir():
                    continue
                if kind == "write":
                    f.write_bytes(f"commit {i} line\n".encode())
                elif kind == "append":
                    with open(f, "ab") as fh:
                        fh.write(f"appended at {i}\n".encode())
                elif kind == "empty":
                    f.write_bytes(b"")
                else:
                    blob = bytes(rng.randrange(256) for _ in range(120))
                    f.write_bytes(blob + b"\x00\xff\xfe")
                live.add(name)
                acts.append(f"{kind} {name}")
            elif kind == "delete" and live:
                victim = rng.choice(sorted(live))
                vf = root / victim
                if vf.is_file():
                    vf.unlink()
                    live.discard(victim)
                    acts.append(f"delete {victim}")
            elif kind == "rename" and live:
                victim = rng.choice(sorted(live))
                to = rng.choice([n for n in NAMES if n != victim])
                vf, tf = root / victim, root / to
                if vf.is_file() and not tf.is_dir():
                    tf.parent.mkdir(parents=True, exist_ok=True)
                    shutil.move(str(vf), str(tf))
                    live.discard(victim)
                    live.add(to)
                    acts.append(f"rename {victim} -> {to}")
            elif kind == "file_to_dir":
                # `swap` becomes a directory where it was a file
                sw = root / "swap"
                if sw.is_file():
                    sw.unlink()
                    live.discard("swap")
                if not sw.exists():
                    sw.mkdir(parents=True, exist_ok=True)
                    (sw / "inside.txt").write_bytes(f"inside at {i}\n".encode())
                    live.add("swap/inside.txt")
                    acts.append("swap: file -> directory")
            elif kind == "dir_to_file":
                sw = root / "swap"
                if sw.is_dir():
                    shutil.rmtree(sw)
                    live = {n for n in live if not n.startswith("swap/")}
                    sw.write_bytes(f"swap is a file at {i}\n".encode())
                    live.add("swap")
                    acts.append("swap: directory -> file")
        git(["add", "-A"], root, env)
        rc, out, err = git(["commit", "-q", "--allow-empty",
                            "-m", f"commit {i}: {'; '.join(acts) or 'nothing'}"],
                           root, env)
        story.append(f"{i}: {'; '.join(acts) or 'nothing'}")
        # occasionally make a real merge commit, so first-parent walking matters
        if rng.random() < 0.15 and i > 1:
            git(["checkout", "-q", "-b", f"side{i}", "HEAD~1"], root, env)
            (root / f"side{i}.txt").write_bytes(f"side {i}\n".encode())
            git(["add", "-A"], root, env)
            git(["commit", "-q", "-m", f"side {i}"], root, env)
            git(["checkout", "-q", "main"], root, env)
            rc, out, err = git(["merge", "-q", "--no-ff", "-m", f"merge side {i}",
                                f"side{i}"], root, env)
            if rc == 0:
                live.add(f"side{i}.txt")
                story.append(f"{i}: merge side{i}")
    return story


def git_tree(root: Path, env) -> dict[str, bytes]:
    rc, out, _ = git(["ls-tree", "-r", "--name-only", "-z", "HEAD"], root, env)
    paths = [p for p in out.split("\0") if p]
    tree = {}
    for p in paths:
        q = subprocess.run(["git", "show", f"HEAD:{p}"], cwd=str(root),
                           capture_output=True, env=env)
        if q.returncode == 0:
            tree[p] = q.stdout
    return tree


def one_run(cfg, seed: int) -> dict:
    rng = random.Random(seed)
    root = Path(cfg.outdir) / f"mogi-{seed}"
    if root.exists():
        shutil.rmtree(root)
    repo, store = root / "gitrepo", root / "store"
    root.mkdir(parents=True)
    store.mkdir()
    env = dict(os.environ)
    env.update({"GIT_AUTHOR_DATE": "2026-01-01T00:00:00+00:00",
                "GIT_COMMITTER_DATE": "2026-01-01T00:00:00+00:00",
                "GIT_CONFIG_GLOBAL": str(root / "gitconfig"),
                "GIT_CONFIG_SYSTEM": "/dev/null"})
    v = {"seed": seed, "commits": cfg.commits, "window": cfg.window,
         "outdir": str(root)}
    try:
        v["story"] = make_history(repo, rng, cfg.commits, env)
        gitdir = repo / ".git"

        # M1: the round trip mogi checks itself
        rc, out, err = run([cfg.mogi, "import", "--history", "--check", gitdir],
                           root, env)
        v["check"] = {"rc": rc, "out": out[-2000:], "err": err[-2000:]}
        if rc != 0:
            raise Fail("M1-round-trip",
                       f"`mogi import --history --check` exited {rc}",
                       {"out": out[-4000:], "err": err[-4000:]})

        # M2: import into a store, which must then load
        argv = [cfg.mogi, "import", "--history", "--mochi"]
        if cfg.window:
            argv += ["--window", cfg.window]
        argv += [gitdir]
        rc, out, err = run(argv, store, env)
        v["import"] = {"rc": rc, "out": out[-2000:], "err": err[-2000:]}
        if rc != 0:
            raise Fail("M2-store-loads", f"`mogi import --mochi` exited {rc}",
                       {"out": out[-4000:], "err": err[-4000:]})
        # `-n`: `mochi log` lists only the 20 most recent changes by default
        # (C27-R-log-parity), and M2 counts them all
        rc, out, err = run([cfg.mochi, "log", "-n", "1000000"], store, env)
        if rc != 0:
            raise Fail("M2-store-loads",
                       f"the imported store does not load: `mochi log` exited {rc}",
                       {"out": out[-4000:], "err": err[-4000:]})
        changes = [ln for ln in out.splitlines() if ln.strip()]
        rc2, fp, _ = git(["rev-list", "--first-parent", "--count", "HEAD"], repo, env)
        want = int(fp.strip()) if rc2 == 0 and fp.strip().isdigit() else None
        v["changes"] = len(changes)
        v["first_parent_commits"] = want
        if want is not None and len(changes) != want:
            raise Fail("M2-store-loads",
                       f"the store has {len(changes)} change(s) for {want} commit(s) "
                       f"along first parents",
                       {"log": out[-4000:]})

        # M3: the store's tree is git's tree, byte for byte
        want_tree = git_tree(repo, env)
        rc, out, err = run([cfg.mochi, "show"], store, env)
        if rc != 0:
            raise Fail("M3-tree-equal", f"`mochi show` exited {rc} on the import",
                       {"out": out[-3000:], "err": err[-3000:]})
        got_paths = [p.strip() for p in out.splitlines() if p.strip()]
        extra = sorted(set(got_paths) - set(want_tree))
        missing = sorted(set(want_tree) - set(got_paths))
        if extra or missing:
            raise Fail("M3-tree-equal",
                       f"the imported tree differs from git's HEAD: "
                       f"{len(missing)} missing, {len(extra)} extra",
                       {"missing": missing[:20], "extra": extra[:20]})
        for pth, wnt in want_tree.items():
            rc, out, err = run([cfg.mochi, "show", pth], store, env)
            if rc != 0:
                raise Fail("M3-tree-equal",
                           f"`mochi show {pth}` exited {rc} on the import",
                           {"err": err[-2000:]})
            got = out.encode("utf8", "surrogateescape")
            if got != wnt:
                raise Fail("M3-tree-equal",
                           f"{pth} differs from git's HEAD "
                           f"({len(got)} B vs {len(wnt)} B)",
                           {"path": pth})
        v["paths"] = len(want_tree)
        v["ok"] = True
    except Fail as f:
        v.update({"ok": False, "prop": f.prop, "detail": f.detail, "extra": f.extra})
    except Exception as e:                        # harness trouble, not a finding
        v.update({"ok": False, "prop": "HARNESS", "detail": f"{type(e).__name__}: {e}"})
    return v


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", nargs="?", default="run", choices=["run", "sweep"])
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--from", dest="frm", type=int, default=1)
    ap.add_argument("--to", type=int, default=10)
    ap.add_argument("--commits", type=int, default=12)
    ap.add_argument("--window", type=int, default=0)
    ap.add_argument("--keep-going", action="store_true")
    ap.add_argument("--outdir", default=None)
    ap.add_argument("--mochi", default=str((HERE / "../../spec/.lake/build/bin/mochi").resolve()))
    ap.add_argument("--mogi", default=str((HERE / "../../spec/.lake/build/bin/mogi").resolve()))
    a = ap.parse_args()
    a.outdir = a.outdir or os.environ.get("FUZZ_OUT") or "/tmp/mogifuzz"
    os.makedirs(a.outdir, exist_ok=True)

    def report(v):
        Path(f"{a.outdir}/mogi-trace-{v['seed']}.json").write_text(json.dumps(v, indent=1))
        if v["ok"]:
            print(f"PASS seed {v['seed']}: {v['commits']} commits, "
                  f"{v.get('changes')} changes, {v.get('paths')} paths")
        else:
            print(f"FAIL seed {v['seed']}: {v.get('prop')}: {v.get('detail')}")
            print(f"  trace: {a.outdir}/mogi-trace-{v['seed']}.json")

    seeds = [a.seed] if a.cmd == "run" else list(range(a.frm, a.to + 1))
    bad = 0
    for s in seeds:
        v = one_run(a, s)
        report(v)
        if not v["ok"]:
            bad += 1
            if not a.keep_going:
                sys.exit(1)
    if len(seeds) > 1:
        print(f"mogi sweep {seeds[0]}..{seeds[-1]}: {bad} failing seed(s)")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
