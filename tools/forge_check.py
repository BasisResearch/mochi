#!/usr/bin/env python3
"""Brute-force check of the forge API (C8) against the real `mochi`.

Builds random repositories with `mochi` (snapshots on main, concurrent
`snapshot --on N` branches, `merge`) and checks every `forge` answer against
an independent model and against `mochi show`:

* changes: exactly the changes made, with their dependencies, agent, intent
  and whether they landed;
* files / conflicts: the same files and the same conflicted set as
  `mochi show` (which uses the proved checkout);
* blame: the hunks' texts concatenate to the file as `mochi show PATH`
  prints it, adjacent hunks name different changes, and every line is
  attributed to the change that created it. Lines are unique tokens that are
  never edited in place or reordered, so the creator of each line is known
  without running any diff: the change whose snapshot first contained it.

Every answer must parse as standard JSON (Python's `json`), and `mochi
forge` must leave `.mochi` byte-for-byte unchanged.

Usage: tools/forge_check.py [ROUNDS] [SEED]   (after `lake build mochi`)
"""
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile

BIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "spec", ".lake", "build", "bin")
MOCHI = os.path.join(BIN, "mochi")


def run(cwd, *args, check=True):
    p = subprocess.run(list(args), cwd=cwd, capture_output=True, text=True)
    if check and p.returncode != 0:
        raise RuntimeError(f"{args} failed: {p.stdout} {p.stderr}")
    return p.stdout


def forge(cwd, *q):
    """`mochi forge Q`, parsed as standard JSON. It must also be read-only:
    the store files are byte-for-byte unchanged."""
    before = [open(os.path.join(cwd, ".mochi", f), "rb").read() for f in ("objects", "log")]
    out = json.loads(run(cwd, MOCHI, "forge", *q))
    after = [open(os.path.join(cwd, ".mochi", f), "rb").read() for f in ("objects", "log")]
    assert before == after, "mochi forge changed the store"
    return out


class Model:
    def __init__(self, cwd, rng):
        self.cwd, self.rng = cwd, rng
        self.creator = {}       # token -> change id that created it
        self.changes = {}       # id -> (deps, agent, intent, landed)
        self.views = {}         # id -> {path: [tokens]} as that change snapshotted it
        self.ntok = 0

    def tok(self, k):
        self.ntok += 1
        return f"t{self.ntok}"

    def head_files(self):
        """{path: lines or None (conflicted)} from `mochi show`; None if the
        tree itself is conflicted."""
        out = {}
        shown = run(self.cwd, MOCHI, "show")
        if shown == "CONFLICT in the tree\n":
            return None
        for line in shown.splitlines():
            if line.endswith("  CONFLICT"):
                out[line[: -len("  CONFLICT")]] = None
            elif line:
                out[line] = run(self.cwd, MOCHI, "show", line).split("\n")
        return out

    def mutate(self, base, k):
        """A new workspace from `base`: inserts of fresh tokens, deletes, new
        files. A conflicted file is rewritten with fresh tokens."""
        new, fresh = {}, []
        for path, lines in base.items():
            if lines is None:
                lines = [self.tok(k) for _ in range(self.rng.randint(1, 3))]
                fresh += lines
            else:
                lines = list(lines)
                for _ in range(self.rng.randint(0, 2)):
                    if lines and self.rng.random() < 0.4:
                        del lines[self.rng.randrange(len(lines))]
                    else:
                        t = self.tok(k)
                        fresh.append(t)
                        lines.insert(self.rng.randint(0, len(lines)), t)
            if lines:
                new[path] = lines
        if not new or self.rng.random() < 0.2:
            path = f"d{self.rng.randint(0, 2)}/f{self.ntok}.txt"
            if path not in new:
                lines = [self.tok(k) for _ in range(self.rng.randint(1, 3))]
                fresh += lines
                new[path] = lines
        return new, fresh

    def snapshot(self, on):
        if on is None:
            base = self.head_files()
            deps = None
        else:
            base = {p: list(ls) for p, ls in self.views[on].items()}
            deps = [on]
        k = 1 + max(self.changes, default=0)
        ws, fresh = self.mutate(base, k)
        d = tempfile.mkdtemp(dir=self.cwd)
        for p, ls in ws.items():
            os.makedirs(os.path.join(d, os.path.dirname(p)), exist_ok=True)
            with open(os.path.join(d, p), "w") as f:
                f.write("\n".join(ls))
        args = [MOCHI, "snapshot"] + (["--on", str(on)] if on is not None else []) + \
            ["--agent", f"agent{k}", "--intent", f"intent{k}", d]
        out = run(self.cwd, *args)
        shutil.rmtree(d)
        assert out.startswith(f"change {k} "), out
        for t in fresh:
            self.creator[t] = k
        if deps is None:
            # `mochi snapshot` on main depends on the frontier; read it back.
            deps = next(c["deps"] for c in forge(self.cwd, "changes")["changes"] if c["id"] == k)
        self.changes[k] = (deps, f"agent{k}", f"intent{k}", on is None)
        self.views[k] = ws

    def merge(self, k):
        run(self.cwd, MOCHI, "merge", str(k))
        deps, a, i, _ = self.changes[k]
        self.changes[k] = (deps, a, i, True)

    def check(self):
        cs = forge(self.cwd, "changes")["changes"]
        got = {c["id"]: (c["deps"], c["agent"], c["intent"], c["landed"]) for c in cs}
        assert got == self.changes, (got, self.changes)
        head = self.head_files()
        files = forge(self.cwd, "files")["files"]
        if head is None:
            # The tree is conflicted: no file has a path.
            assert files is None
            for c in forge(self.cwd, "conflicts")["conflicts"]:
                assert c["path"] is None
            return -1
        assert {"/".join(f["path"]): f["clean"] for f in files} == {p: ls is not None for p, ls in head.items()}
        conf = forge(self.cwd, "conflicts")["conflicts"]
        # Every conflicted inode is listed; the live ones are the files `mochi
        # show` marks (dead inodes can be conflicted too, with no path).
        assert sorted("/".join(c["path"]) for c in conf if c["path"] is not None) == \
            sorted(p for p, ls in head.items() if ls is None)
        for p, ls in head.items():
            b = forge(self.cwd, "blame", p)
            if ls is None:
                assert b["hunks"] is None, b
                continue
            hs = b["hunks"]
            texts = [ln["text"] for h in hs for ln in h["lines"]]
            assert texts == ls, (p, texts, ls)
            for h1, h2 in zip(hs, hs[1:]):
                assert h1["change"] != h2["change"], hs
            for h in hs:
                assert h["lines"], hs
                assert h["agent"] == f"agent{h['change']}" and h["intent"] == f"intent{h['change']}"
                for ln in h["lines"]:
                    assert self.creator[ln["text"]] == h["change"], (p, ln, h["change"])
        return len([c for c in conf if c["path"] is not None])


def main():
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    steps = conflicts = trees = 0
    for r in range(rounds):
        rng = random.Random(seed * 1000 + r)
        cwd = tempfile.mkdtemp()
        try:
            run(cwd, MOCHI, "init")
            m = Model(cwd, rng)
            for _ in range(rng.randint(3, 10)):
                pending = [k for k, c in m.changes.items() if not c[3]]
                landed = [k for k, c in m.changes.items() if c[3]]
                x = rng.random()
                if pending and x < 0.3:
                    m.merge(rng.choice(pending))
                elif landed and x < 0.6:
                    m.snapshot(rng.choice(landed))
                else:
                    m.snapshot(None)
                n = m.check()
                steps += 1
                if n < 0:
                    trees += 1
                    break
                conflicts += n
        finally:
            shutil.rmtree(cwd)
    print(f"forge_check: {rounds} repositories, {steps} states, {conflicts} conflicted-file observations, {trees} conflicted trees, 0 mismatches")


if __name__ == "__main__":
    main()
