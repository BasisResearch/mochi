#!/usr/bin/env python3
"""Brute-force check of the forge API (C8) against the real `mochi`.

Builds random repositories with `mochi` (landings on main, some from workspaces
main has moved past, on an archive that already holds two concurrent changes and
their merge) and checks every `forge` answer against an independent model and
against `mochi show`:

* changes: exactly the changes made, with their dependencies, agent, intent
  and whether they landed. A refused landing leaves no change, no conflict and
  no byte in the store;
* files / conflicts: the same files as `mochi show` (which uses the proved
  checkout), and never a conflict;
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
from pathlib import Path
from fuzz.checked_genesis import genesis

BIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "spec", ".lake", "build", "bin")
MOCHI = os.path.join(BIN, "mochi")
ENV = dict(os.environ, MOCHI_DISK_FLOOR="0", MOCHI_AUTO_UPGRADE="0")


def run(cwd, *args, check=True):
    p = subprocess.run(list(args), cwd=cwd, env=ENV, capture_output=True, text=True)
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


KEYS = ("a.txt", "b.txt", "d0/c.txt")


class Model:
    """The model starts from the archive `main` migrates: change 1 is the source, 2 and 3
    are concurrent edits of it and 4 is their merge."""

    def __init__(self, cwd, rng, creator):
        self.cwd, self.rng = cwd, rng
        self.creator = dict(creator)    # line -> change id that created it
        self.changes = {1: ([], "fixture", "genesis", True), 2: ([1], "left", "left edit", True),
                        3: ([1], "right", "right edit", True), 4: ([2, 3], "fixture", "merge", True)}
        self.ntok = 0
        self.next = 5           # the next change id
        self.open = []          # workspaces made before some landing
        self.refused = 0

    def tok(self):
        self.ntok += 1
        return f"t{self.ntok}"

    def head_files(self):
        """{path: lines} from `mochi show`."""
        out = {}
        for line in run(self.cwd, MOCHI, "show").splitlines():
            assert "CONFLICT" not in line, line
            out[line] = run(self.cwd, MOCHI, "show", line).split("\n")
        return out

    def checkout(self):
        name = f"w{len(os.listdir(os.path.join(self.cwd, 'ws'))) if os.path.isdir(os.path.join(self.cwd, 'ws')) else 0}"
        run(self.cwd, MOCHI, "workspace", "new", name, "--base", "head")
        return name

    def mutate(self, ws):
        """Inserts of fresh tokens, deletes and new files, outside the policy project."""
        fresh, base = [], {}
        for path in sorted(p for p in ws.rglob("*") if p.is_file()):
            rel = str(path.relative_to(ws))
            if not rel.startswith((".mochi/", "spec/")):
                base[rel] = path.read_text().split("\n")
        picked = self.rng.sample(sorted(base), self.rng.randint(0, min(2, len(base))))
        for rel in picked:
            lines = base[rel]
            for _ in range(self.rng.randint(1, 2)):
                if lines and self.rng.random() < 0.4:
                    del lines[self.rng.randrange(len(lines))]
                else:
                    fresh.append(self.tok())
                    lines.insert(self.rng.randint(0, len(lines)), fresh[-1])
            if lines:
                (ws / rel).write_text("\n".join(lines))
            else:
                (ws / rel).unlink()
        if not fresh or self.rng.random() < 0.2:
            new = ws / f"d{self.rng.randint(0, 2)}/f{self.ntok}.txt"
            lines = [self.tok() for _ in range(self.rng.randint(1, 3))]
            fresh += lines
            new.parent.mkdir(exist_ok=True)
            new.write_text("\n".join(lines))
        return fresh

    def land(self, name):
        """Land `name`. It becomes the next change on main, or nothing at all."""
        fresh, k = self.mutate(Path(self.cwd, "ws", name)), self.next
        before = [Path(self.cwd, ".mochi", f).read_bytes() for f in ("objects", "log")]
        p = subprocess.run([MOCHI, "land", "--agent", f"agent{k}", "--intent", f"intent{k}", name],
                           cwd=self.cwd, env=ENV, capture_output=True, text=True)
        if p.returncode:
            assert p.returncode == 1 and "private proposal " in p.stderr, (p.stdout, p.stderr)
            assert before == [Path(self.cwd, ".mochi", f).read_bytes() for f in ("objects", "log")]
            self.refused += 1
            return
        assert p.stdout.startswith(f"change {k} "), p.stdout
        self.creator.update({t: k for t in fresh})
        self.changes[k] = ([k - 1], f"agent{k}", f"intent{k}", True)
        self.next += 1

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

        # raw / raws: the exact bytes `mochi show PATH` prints.
        rs = {"/".join(r["path"]): r["raw"] for r in forge(self.cwd, "raws")["raws"]}
        assert set(rs) == set(live), (sorted(rs), sorted(live))
        for p, ls in head.items():
            one = forge(self.cwd, "raw", p)
            assert one["path"] == p and one["raw"] == rs[p], (p, one, rs[p])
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
        head = self.head_files()
        files = forge(self.cwd, "files")["files"]
        assert {"/".join(f["path"]): f["clean"] for f in files} == dict.fromkeys(head, True)
        assert forge(self.cwd, "conflicts")["conflicts"] == []
        blames = {}
        for p, ls in head.items():
            b = forge(self.cwd, "blame", p)
            blames[p] = b
            hs = b["hunks"]
            texts = [ln["text"] for h in hs for ln in h["lines"]]
            assert texts == ls, (p, texts, ls)
            for h1, h2 in zip(hs, hs[1:]):
                assert h1["change"] != h2["change"], hs
            for h in hs:
                assert h["lines"], hs
                assert (h["agent"], h["intent"]) == self.changes[h["change"]][1:3], h
                for ln in h["lines"]:
                    assert self.creator[ln["text"]] == h["change"], (p, ln, h["change"])
        self.check_views(head, files, blames)


def main():
    rounds = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    steps = refused = 0
    with tempfile.TemporaryDirectory(prefix="forge-check-") as tmp:
        source, store = Path(tmp, "source"), Path(tmp, "store")
        (source / "d0").mkdir(parents=True)
        for name in KEYS:
            (source / name).write_text(f"{name} one\n{name} two")
        ENV.update(genesis(MOCHI, MOCHI + "d", store, source, stale=(
            {KEYS[0]: b"a.txt one\nleft"}, {KEYS[1]: b"right\nb.txt two"}, KEYS[0])))
        creator = {"left": 2, "right": 3}
        for name in run(store, MOCHI, "show").splitlines():
            for line in run(store, MOCHI, "show", name).split("\n"):
                creator.setdefault(line, 1)
        for r in range(rounds):
            rng = random.Random(seed * 1000 + r)
            cwd = os.path.join(tmp, f"round{r}")
            shutil.copytree(store, cwd)
            m = Model(cwd, rng, creator)
            m.check()
            for _ in range(rng.randint(3, 6)):
                if rng.random() < 0.5:
                    m.open.append(m.checkout())     # lands later, when main may have moved
                if m.open and rng.random() < 0.5:
                    m.land(m.open.pop(0))
                else:
                    m.land(m.checkout())
                m.check()
                steps += 1
            refused += m.refused
            shutil.rmtree(cwd)
    print(f"forge_check: {rounds} repositories, {steps} landings, {refused} refused, 0 mismatches "
          f"(changes, files, conflicts, blame, tree, history, histories, change, search, raw)")


if __name__ == "__main__":
    main()
