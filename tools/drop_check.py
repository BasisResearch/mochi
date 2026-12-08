#!/usr/bin/env python3
"""Brute force: no landing or resolve silently drops another landing's edit
(Agent/Dropped.lean, docs/agent-workflow.md), on the real `mochi`.

Random runs of agents on a few small files. Agents insert lines that are unique
markers, land, delete files, create the same new file concurrently, and resolve
open conflicts in fresh workspaces, several at once (the E1 run r3 bug: two
agents fixing the same conflict on different bases). A resolver keeps every
marker it can see (the file, its sides under .mochi/conflicts/, the
NAME~F<inode> copies of a tree conflict, and the lines `mochi conflicts` lists
for dropped edits), as a careful agent would.

Checked after every step:
  * no silent drop: every marker of a landed change is on main (a file, a side of
    a conflicted file, or a NAME~F copy) or in the lines of an open `dropped`
    item, unless an agent that had it in its workspace deleted the file;
  * a conflicted tree has open items;
  * `mochi workspace new --base head` works on every main;
  * at the end, after resolvers settle everything: nothing open, and every
    marker not deleted on purpose is in a plain file of main.

Usage: tools/drop_check.py SEED RUNS   (after `lake build mochi`)
"""
import json, os, random, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MOCHI = os.environ.get("MOCHI_BIN") or os.path.join(HERE, "..", "spec", ".lake", "build", "bin", "mochi")


class Fail(Exception):
    pass


def run(cwd, *args, ok=(0, 3, 4, 5)):
    r = subprocess.run([MOCHI, *args], cwd=cwd, capture_output=True, text=True)
    if r.returncode not in ok:
        raise Fail(f"mochi {' '.join(args)}: exit {r.returncode}: {r.stdout}{r.stderr}")
    return r


def conflicts(cwd):
    r = run(cwd, "conflicts", "--json")
    return json.loads(r.stdout)


def files_of(d):
    """Every file under d (not .mochi), and every side under .mochi/conflicts."""
    plain, extra = {}, []
    for root, dirs, fs in os.walk(d):
        rel = os.path.relpath(root, d)
        if rel.split(os.sep)[0] == ".mochi":
            if rel.startswith(os.path.join(".mochi", "conflicts")):
                extra += [open(os.path.join(root, f), errors="replace").read() for f in fs]
            continue
        for f in fs:
            p = os.path.normpath(os.path.join(rel, f))
            plain[p] = open(os.path.join(root, f), errors="replace").read()
    return plain, extra


def markers(text):
    return {ln.strip() for ln in text.splitlines() if ln.strip().startswith("M_")}


class Run:
    def __init__(self, rng, d):
        self.rng, self.d = rng, d
        self.n = 0
        self.landed = set()      # markers in landed changes
        self.excused = set()     # markers deleted on purpose by an agent that had them
        self.ws = {}             # workspace -> markers deleted in it (excused if it lands)
        self.k = 0
        os.makedirs(os.path.join(d, "src"))
        for name in ("a.py", "b.py"):
            with open(os.path.join(d, "src", name), "w") as f:
                f.write("".join(f"line {i}\n" for i in range(6)))
        run(d, "init")
        run(d, "snapshot", "--agent", "human", "src")

    def wsdir(self, w):
        return os.path.join(self.d, "ws", w)

    def new_ws(self):
        self.k += 1
        w = f"w{self.k}"
        r = run(self.d, "workspace", "new", w, "--base", "head", ok=(0,))
        self.ws[w] = set()
        return w

    def fresh_check(self):
        w = self.new_ws()   # must work on any main
        plain, extra = files_of(self.wsdir(w))
        run(self.d, "workspace", "rm", w)
        del self.ws[w]
        return plain, extra

    def marker(self, w):
        self.n += 1
        return f"M_{w}_{self.n}"

    def edit(self, w):
        plain, _ = files_of(self.wsdir(w))
        names = sorted(plain) or []
        roll = self.rng.random()
        if roll < 0.12 and names:
            p = self.rng.choice(names)        # delete a file: its markers are decided about
            self.ws[w] |= markers(plain[p])
            os.remove(os.path.join(self.wsdir(w), p))
            return
        if roll < 0.25:
            p = self.rng.choice(["new.py", "c.py"])   # maybe the same new file as another agent
        else:
            p = self.rng.choice(names) if names else "a.py"
        path = os.path.join(self.wsdir(w), p)
        lines = open(path).read().splitlines() if os.path.exists(path) else []
        i = self.rng.randint(0, len(lines))
        lines.insert(i, self.marker(w))
        with open(path, "w") as f:
            f.write("\n".join(lines) + "\n")

    def land(self, w, ids=None):
        plain, _ = files_of(self.wsdir(w))
        mine = set().union(*[markers(t) for t in plain.values()]) if plain else set()
        args = ["resolve", *ids, "--workspace", w] if ids else ["land", w]
        r = run(self.d, *args, ok=(0, 1, 3, 4, 5))
        if r.returncode == 1:
            if "landing refused" in (r.stdout + r.stderr) or "unknown conflict" in (r.stdout + r.stderr) \
                    or "main has moved" in (r.stdout + r.stderr):
                return False
            raise Fail(f"{' '.join(args)}: {r.stdout}{r.stderr}")
        self.landed |= mine
        self.excused |= self.ws[w]
        self.ws[w] = set()
        return True

    def resolver(self):
        """A careful resolver on main: keep every marker it can see."""
        w = self.new_ws()
        info = conflicts(self.d)
        opn = info["open"]
        if not opn:
            return w, []
        d = self.wsdir(w)
        plain, extra = files_of(d)
        dropped_lines = {}
        for it in info["items"]:
            if it.get("kind") == "dropped" and it.get("open"):
                for ls in it.get("lines", []):
                    dropped_lines.setdefault(it["path"], set()).update(markers("\n".join(ls)))
        # fold NAME~F<inode> copies into NAME
        for p in sorted(plain):
            if "~F" in p:
                base = p.split("~F")[0]
                keep = open(os.path.join(d, base)).read().splitlines() if os.path.exists(os.path.join(d, base)) else []
                have = markers("\n".join(keep))
                keep += [m for m in sorted(markers(plain[p])) if m not in have]
                with open(os.path.join(d, base), "w") as f:
                    f.write("\n".join(keep) + "\n")
                os.remove(os.path.join(d, p))
        # conflicted files: add every side's markers
        side_marks = set().union(*[markers(t) for t in extra]) if extra else set()
        for p, ms in list(dropped_lines.items()):
            side_marks |= ms
        plain, _ = files_of(d)
        for p in plain:
            pass
        if side_marks:
            # put each missing marker into the file it came from, if we can tell; else a.py
            have = set().union(*[markers(t) for t in plain.values()]) if plain else set()
            missing = sorted(side_marks - have - self.excused)
            by_path = {}
            for path, ms in dropped_lines.items():
                for m in ms:
                    by_path[m] = path
            for m in missing:
                p = by_path.get(m) or next((q for q in sorted(plain) if not q.startswith(".")), "a.py")
                fp = os.path.join(d, p)
                os.makedirs(os.path.dirname(fp), exist_ok=True)
                lines = open(fp).read().splitlines() if os.path.exists(fp) else []
                lines.append(m)
                with open(fp, "w") as f:
                    f.write("\n".join(lines) + "\n")
        return w, opn

    def check(self, final=False):
        plain, extra = self.fresh_check()
        info = conflicts(self.d)
        visible = set().union(*[markers(t) for t in plain.values()]) if plain else set()
        visible |= set().union(*[markers(t) for t in extra]) if extra else set()
        listed = set()
        for it in info["items"]:
            if it.get("kind") == "dropped" and it.get("open"):
                for ls in it.get("lines", []):
                    listed |= markers("\n".join(ls))
        lost = self.landed - self.excused - visible - listed
        if lost:
            raise Fail(f"silently dropped: {sorted(lost)}; open: {info['open']}")
        tree_bad = any(it.get("kind") == "tree" for it in info["items"])
        if any("~F" in p for p in plain) and not tree_bad:
            raise Fail("a NAME~F copy on main with no tree item")
        if final:
            if info["open"]:
                raise Fail(f"still open after resolving: {info['open']}")
            clean = set().union(*[markers(t) for t in plain.values()]) if plain else set()
            missing = self.landed - self.excused - clean
            if missing:
                raise Fail(f"not on main after resolving: {sorted(missing)}")


def one(seed):
    rng = random.Random(seed)
    d = tempfile.mkdtemp(prefix="dropck")
    try:
        R = Run(rng, d)
        agents = [R.new_ws() for _ in range(rng.randint(2, 4))]
        for _ in range(rng.randint(4, 10)):
            roll = rng.random()
            if roll < 0.55:
                w = rng.choice(agents)
                for _ in range(rng.randint(1, 3)):
                    R.edit(w)
                if R.land(w) is False:
                    agents.remove(w); agents.append(R.new_ws())
            elif roll < 0.85:
                # concurrent resolvers: each makes its workspace before any lands
                rs = [R.resolver() for _ in range(rng.randint(1, 3))]
                for w, ids in rs:
                    if ids:
                        R.land(w, ids)
            else:
                agents.append(R.new_ws())
            R.check()
        # settle: resolvers one at a time until nothing is open
        for _ in range(8):
            if not conflicts(d)["open"]:
                break
            w, ids = R.resolver()
            if ids:
                R.land(w, ids)
        R.check(final=True)
        return None
    except Fail as e:
        return f"seed {seed}: {e} (store kept at {d})"
    finally:
        if not os.environ.get("KEEP"):
            shutil.rmtree(d, ignore_errors=True)


def main():
    seed, runs = int(sys.argv[1]), int(sys.argv[2])
    bad = 0
    for k in range(runs):
        msg = one(seed * 100003 + k)
        if msg:
            bad += 1
            print("FAIL", msg)
            if bad >= 5:
                break
    print(f"drop_check: {runs} runs, {bad} failures")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
