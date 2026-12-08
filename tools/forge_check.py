#!/usr/bin/env python3
"""Brute-force check of the forge API (C8) against the real `mochi`.

Builds random repositories with `mochi` (snapshots on main, concurrent
`snapshot --on N` branches, `merge`) and checks every `forge` answer against
an independent model and against `mochi show`:

* changes: exactly the changes made, with their dependencies, agent, intent
  and whether they landed, except `merge heads` changes: each listed change's
  dependencies are folded through them, and the past each listed change
  reaches through the folded dependencies is its past in the store minus the
  merges (`Repo.changes_past_iff`);
* files / conflicts: the same files and the same conflicted set as
  `mochi show` (which uses the proved checkout); conflicts lists only files
  in main's tree, never an inode a snapshot re-created (counted as "dead
  conflicted inodes", each one the old definition listed);
* blame: the hunks' texts concatenate to the file as `mochi show PATH`
  prints it, adjacent hunks name different changes, and every line is
  attributed to the change that created it. Lines are unique tokens that are
  never edited in place or reordered, so the creator of each line is known
  without running any diff: the change whose snapshot first contained it;
* the C16 views (docs/forge-ui-plan.md): `tree DIR` lists exactly the
  children of each directory of `files`; `history PATH` is the landed changes
  under it, equal to the union over the live files it covers and containing
  every change blame attributes a line there to; `histories` agrees with
  `history` path by path; `change N`'s inserted ids at a file key cover
  exactly the lines blame attributes to N there (every other id it inserted
  was deleted since); `search T` for a line's unique token finds that line and
  no other, attributed to the change that created it.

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
        self.seen_conflicted, self.dead_conflicted = set(), set()
        self.next = 1           # the next change id
        self.real = {}          # id -> its dependencies in the store (merges too)
        self.landed_ids = set() # landed ids, merges too
        self.merges = set()     # `merge heads` changes (no edits): folded out of `changes`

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
        k = self.next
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
            deps = self.frontier()   # `mochi snapshot` on main depends on the frontier
        self.next += 1
        self.real[k] = deps
        if on is None:
            self.landed_ids.add(k)
        self.changes[k] = (self.fold(deps), f"agent{k}", f"intent{k}", on is None)
        self.views[k] = ws

    def frontier(self):
        """main's heads: landed changes no landed change depends on."""
        used = {d for k in self.landed_ids for d in self.real[k]}
        return sorted(k for k in self.landed_ids if k not in used)

    def fold(self, deps):
        """Dependencies with `merge heads` changes folded through, independently
        of `Forge/Fold.lean`: replace a merge by its dependencies, repeatedly."""
        out, todo, seen = set(), list(deps), set()
        while todo:
            d = todo.pop()
            if d in seen:
                continue
            seen.add(d)
            if d in self.merges:
                todo += self.real[d]
            else:
                out.add(d)
        return sorted(out)

    def merge_heads(self):
        k = self.next
        out = run(self.cwd, MOCHI, "merge-heads", "--agent", f"agent{k}", "--intent", "merge heads")
        assert out.startswith(f"change {k} "), out
        self.next += 1
        self.real[k] = self.frontier()
        self.landed_ids.add(k)
        self.merges.add(k)

    def past(self, edges, k):
        """Every change reachable from k along edges (k -> deps)."""
        out, todo = set(), list(edges[k])
        while todo:
            d = todo.pop()
            if d not in out:
                out.add(d)
                todo += edges.get(d, [])
        return out

    def merge(self, k):
        run(self.cwd, MOCHI, "merge", str(k))
        self.landed_ids.add(k)
        deps, a, i, _ = self.changes[k]
        self.changes[k] = (deps, a, i, True)

    def dirs_of(self, paths):
        """Every directory of a set of paths: the root and every ancestor."""
        out = {""}
        for p in paths:
            cs = p.split("/")[:-1]
            for k in range(len(cs) + 1):
                out.add("/".join(cs[:k]))
        return out

    def check_views(self, head, files, blames):
        """The C16 queries, against the same model."""
        live = {"/".join(f["path"]): f for f in files}

        # tree: every directory's children, and nothing else.
        dirs = self.dirs_of(live)
        for d in dirs:
            es = forge(self.cwd, "tree", d)["entries"] if d else forge(self.cwd, "tree")["entries"]
            want = {}
            for p, f in live.items():
                rest = p[len(d) + 1:] if d else p
                if d and not p.startswith(d + "/"):
                    continue
                head_name, _, tail = rest.partition("/")
                if tail:
                    want[(head_name, True)] = None
                else:
                    want[(head_name, False)] = f
            got = {(e["name"], e["dir"]): e for e in es}
            assert set(got) == set(want), (d, sorted(got), sorted(want))
            for (name, isdir), e in got.items():
                if isdir:
                    assert e["inode"] is None and e["clean"] is True, e
                else:
                    f = want[(name, isdir)]
                    assert e["inode"] == f["inode"] and e["clean"] == f["clean"], (e, f)
        extra = forge(self.cwd, "tree", "no/such/dir")["entries"]
        assert extra == [], extra

        # histories: one answer per directory and live file, agreeing with `history`.
        hs = {"/".join(h["path"]): h["changes"] for h in forge(self.cwd, "histories")["histories"]}
        assert set(hs) == dirs | set(live), (sorted(hs), sorted(dirs | set(live)))
        landed = {k for k, c in self.changes.items() if c[3]}
        for p, ids in hs.items():
            one = [c["id"] for c in forge(self.cwd, "history", p)["changes"]]
            assert one == ids, (p, one, ids)
            assert set(ids) <= landed, (p, ids)
            assert ids == sorted(ids), (p, ids)          # store order
            # a directory's history is the union of the live files under it
            under = [q for q in live if q == p or q.startswith(p + "/") or p == ""]
            assert set(ids) == {i for q in under for i in hs[q]}, (p, ids, under)
            # every change blame attributes a line to is in that file's history
            b = blames.get(p)
            if b and b["hunks"]:
                assert {h["change"] for h in b["hunks"]} <= set(ids), (p, ids)

        # change N: what it inserted at a file key covers what blame attributes to it.
        for k in sorted(self.changes):
            a = forge(self.cwd, "change", str(k))
            assert a["info"] is not None and a["info"]["id"] == k, a
            by_key = {"/".join(e["key"]): e for e in a["edits"]}
            assert sorted(by_key) == sorted("/".join(w) for w in a["info"]["writes"]), a
            for p, b in blames.items():
                if not b["hunks"]:
                    continue
                key = "f/" + str(b["inode"])
                mine = {ln["id"] for h in b["hunks"] if h["change"] == k for ln in h["lines"]}
                ins = {ln["id"] for ln in by_key.get(key, {"ins": []})["ins"]} if key in by_key else set()
                assert mine <= ins, (k, p, sorted(mine), sorted(ins))
                texts = {ln["id"]: ln["text"] for ln in by_key[key]["ins"]} if key in by_key else {}
                for h in b["hunks"]:
                    if h["change"] != k:
                        continue
                    for ln in h["lines"]:
                        assert texts[ln["id"]] == ln["text"], (k, p, ln, texts.get(ln["id"]))
        a = forge(self.cwd, "change", str(self.next))
        assert a["info"] is None and a["edits"] == [], a

        # raw / raws: the exact bytes `mochi show PATH` prints, and null for a
        # conflicted file.
        rs = {"/".join(r["path"]): r["raw"] for r in forge(self.cwd, "raws")["raws"]}
        assert set(rs) == set(live), (sorted(rs), sorted(live))
        for p, ls in head.items():
            one = forge(self.cwd, "raw", p)
            assert one["path"] == p and one["raw"] == rs[p], (p, one, rs[p])
            if ls is None:
                assert rs[p] is None, (p, rs[p])
                continue
            want = "\n".join(ls).encode()
            assert bytes(rs[p]) == want, (p, rs[p], want)
        assert forge(self.cwd, "raw", "no/such/file") == {"noFile": "no/such/file"}

        # search: every line of a clean live file containing the needle, in
        # file order then document order, each attributed to its creator.
        needles = {ln["text"] for b in blames.values() if b["hunks"]
                   for h in b["hunks"] for ln in h["lines"] if ln["text"]}
        needles |= {"t", "d1/", "nothing-here"}
        for needle in sorted(needles)[:4]:
            r = forge(self.cwd, "search", needle)
            want = []
            for f in files:
                p = "/".join(f["path"])
                b = blames.get(p)
                if not b or not b["hunks"]:
                    continue
                for h in b["hunks"]:
                    for ln in h["lines"]:
                        if needle in ln["text"]:
                            want.append((p, ln["id"], h["change"], ln["text"]))
            got = [("/".join(x["path"]), x["line"], x["change"], x["text"]) for x in r["lines"]]
            assert got == want, (needle, got, want)
            for x in r["lines"]:
                assert self.creator[x["text"]] == x["change"], x
            wantp = [(f["inode"], "/".join(f["path"])) for f in files if needle in "/".join(f["path"])]
            gotp = [(x["inode"], "/".join(x["path"])) for x in r["paths"]]
            assert gotp == wantp, (needle, gotp, wantp)

    def check(self):
        cs = forge(self.cwd, "changes")["changes"]
        got = {c["id"]: (sorted(c["deps"]), c["agent"], c["intent"], c["landed"]) for c in cs}
        assert got == self.changes, (got, self.changes)
        # Folding keeps the past (`Repo.changes_past_iff`): between the changes
        # listed, the folded dependencies reach exactly what the store's reach.
        folded = {c["id"]: c["deps"] for c in cs}
        for k in folded:
            assert self.past(folded, k) == self.past(self.real, k) - self.merges, (k, folded, self.real)
        self.merges_seen = len(self.merges)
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
        # Exactly the conflicted files of main: the files `mochi show` marks,
        # each with its live path. An inode that was conflicted and is no
        # longer in the tree (a snapshot re-creates a conflicted file under a
        # new inode) is not listed (`Repo.mem_conflicts`).
        live = {f["inode"]: "/".join(f["path"]) for f in files}
        assert all(c["path"] is not None and live.get(c["inode"]) == "/".join(c["path"]) for c in conf), conf
        assert sorted("/".join(c["path"]) for c in conf) == sorted(p for p, ls in head.items() if ls is None)
        listed = {c["inode"] for c in conf}
        self.seen_conflicted |= listed
        self.dead_conflicted |= {f for f in self.seen_conflicted if f not in live}
        blames = {}
        for p, ls in head.items():
            b = forge(self.cwd, "blame", p)
            blames[p] = b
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
        self.check_views(head, files, blames)
        return len([c for c in conf if c["path"] is not None])


def main():
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    steps = conflicts = trees = dead = merges = 0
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
                elif x < 0.4 and len(m.frontier()) > 1:
                    m.merge_heads()
                elif landed and x < 0.65:
                    m.snapshot(rng.choice(landed))
                else:
                    m.snapshot(None)
                n = m.check()
                steps += 1
                if n < 0:
                    trees += 1
                    break
                conflicts += n
            dead += len(m.dead_conflicted)
            merges += len(m.merges)
        finally:
            shutil.rmtree(cwd)
    print(f"forge_check: {rounds} repositories, {steps} states, {conflicts} conflicted-file "
          f"observations, {dead} dead conflicted inodes not listed, {merges} merge-heads changes folded, {trees} conflicted trees, 0 mismatches "
          f"(changes, files, conflicts, blame, tree, history, histories, change, search, raw)")


if __name__ == "__main__":
    main()
