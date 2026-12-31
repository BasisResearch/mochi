#!/usr/bin/env python3
"""Brute force: no landing silently drops another landing's edit
(Agent/Dropped.lean, docs/agent-workflow.md), on the real `mochi`.

Random runs of agents on a few small files. Agents insert lines that are unique
markers, land, delete files and create the same new file concurrently. A refused
agent's edit is redone by a reviewer in a fresh workspace, several at once (the E1
run r3 bug: two agents fixing the same thing on different bases). A reviewer keeps
every marker of main and of the refused proposal, as a careful agent would.

Checked after every step:
  * no silent drop: every marker of a landed change is in a file of main, unless
    an agent that had it in its workspace deleted it;
  * a refusal changes nothing: the store and the workspace keep their bytes, and
    the private proposal holds every file as the agent wrote it;
  * main has no open item and no NAME~F copy, and `mochi workspace new --base head`
    works on it;
  * at the end every refused proposal has been reviewed onto main.

Usage: tools/drop_check.py SEED RUNS   (after `lake build mochi`)
"""
import json, os, random, re, shutil, subprocess, sys, tempfile
from pathlib import Path
from fuzz.checked_genesis import genesis

BIN = Path(__file__).resolve().parents[1] / "spec/.lake/build/bin"
MOCHI = str(BIN / "mochi")
ENV = dict(os.environ, MOCHI_DISK_FLOOR="0", MOCHI_AUTO_UPGRADE="0")


class Fail(Exception):
    pass


def run(cwd, *args, ok=(0,)):
    r = subprocess.run([MOCHI, *args], cwd=cwd, env=ENV, capture_output=True, text=True)
    if r.returncode not in ok:
        raise Fail(f"mochi {' '.join(args)}: exit {r.returncode}: {r.stdout}{r.stderr}")
    return r


def files_of(d):
    """Every file under d, but not .mochi."""
    return {str(p.relative_to(d)): p.read_text() for p in sorted(Path(d).rglob("*"))
            if p.is_file() and ".mochi" not in p.relative_to(d).parts}


def markers(text):
    return {ln.strip() for ln in text.splitlines() if ln.strip().startswith("M_")}


def marks(files):
    return set().union(*map(markers, files.values()))


class Run:
    def __init__(self, rng, d, seed):
        self.rng, self.d = rng, d
        self.n = self.k = 0
        self.landed = set()      # markers in landed changes
        self.excused = set()     # markers deleted on purpose by an agent that had them
        self.base = {}           # workspace -> its files at checkout
        self.refused = {}        # refused workspace -> its files
        shutil.copytree(seed, d, dirs_exist_ok=True)

    def wsdir(self, w):
        return os.path.join(self.d, "ws", w)

    def new_ws(self):
        self.k += 1
        w = f"w{self.k}"
        run(self.d, "workspace", "new", w, "--base", "head")
        self.base[w] = files_of(self.wsdir(w))
        return w

    def store(self):
        return [Path(self.d, ".mochi", f).read_bytes() for f in ("objects", "log")]

    def edit(self, w):
        plain = files_of(self.wsdir(w))
        names = sorted(p for p in plain if not p.startswith("spec/"))   # not the policy project
        roll = self.rng.random()
        if roll < 0.12 and len(names) > 1:
            os.remove(os.path.join(self.wsdir(w), self.rng.choice(names)))
            return
        if roll < 0.25:
            p = self.rng.choice(["new.py", "c.py"])   # maybe the same new file as another agent
        else:
            p = self.rng.choice(names) if names else "a.py"
        lines = plain.get(p, "").splitlines()
        self.n += 1
        lines.insert(self.rng.randint(0, len(lines)), f"M_{w}_{self.n}")
        Path(self.wsdir(w), p).write_text("\n".join(lines) + "\n")

    def land(self, w):
        mine, before = files_of(self.wsdir(w)), self.store()
        r = run(self.d, "land", w, ok=(0, 1))
        if r.returncode == 0:
            self.landed |= marks(mine)
            self.excused |= marks(self.base[w]) - marks(mine)
            self.base[w] = mine
            return True
        key = re.search(r"private proposal (P-[\w-]+)", r.stderr)
        if not key:
            raise Fail(f"land {w}: {r.stdout}{r.stderr}")
        if self.store() != before or files_of(self.wsdir(w)) != mine:
            raise Fail(f"refusing {w} changed the store or the workspace")
        for p, text in mine.items():
            if run(self.d, "proposal", "file", key[1], p).stdout != text:
                raise Fail(f"proposal {key[1]} does not hold {p} of {w}")
        self.refused[w] = mine
        self.why = r.stderr.strip().splitlines()[0]
        return False

    def reviewer(self, old):
        """A careful review of a refused edit: main's lines, then the refused markers."""
        w = self.new_ws()
        have = marks(self.base[w]) | marks(self.base[old])
        for p, text in self.refused[old].items():
            add = [ln for ln in text.splitlines() if ln in markers(text) - have]
            if add:
                path = Path(self.wsdir(w), p)
                path.write_text((path.read_text() if path.exists() else "") + "\n".join(add) + "\n")
        return w

    def review(self, olds):
        """Each reviewer makes its workspace before any lands; a refused one starts over."""
        for old, w in [(old, self.reviewer(old)) for old in olds]:
            if self.land(w):
                del self.refused[old]
            else:
                del self.refused[w]

    def check(self, final=False):
        w = self.new_ws()   # must work on any main
        plain = files_of(self.wsdir(w))
        run(self.d, "workspace", "rm", w)
        lost = self.landed - self.excused - marks(plain)
        if lost:
            raise Fail(f"silently dropped: {sorted(lost)}")
        opn = json.loads(run(self.d, "conflicts", "--json").stdout)["open"]
        if opn or any("~F" in p for p in plain):
            raise Fail(f"main has open items: {opn} {sorted(plain)}")
        if final and self.refused:
            raise Fail(f"never reviewed: {sorted(self.refused)}: {self.why}")


def one(seed, store):
    rng = random.Random(seed)
    d = tempfile.mkdtemp(prefix="dropck")
    ok = False
    try:
        R = Run(rng, d, store)
        agents = [R.new_ws() for _ in range(rng.randint(2, 4))]
        for _ in range(rng.randint(4, 10)):
            roll = rng.random()
            if roll < 0.55:
                w = rng.choice(agents)
                for _ in range(rng.randint(1, 3)):
                    R.edit(w)
                if not R.land(w):
                    agents.remove(w); agents.append(R.new_ws())
            elif roll < 0.85:
                R.review(rng.sample(sorted(R.refused), min(len(R.refused), rng.randint(1, 3))))
            else:
                agents.append(R.new_ws())
            R.check()
        for old in sorted(R.refused):
            R.review([old])
        R.check(final=True)
        ok = True
        return None
    except Fail as e:
        return f"seed {seed}: {e} (store kept at {d})"
    finally:
        if ok and not os.environ.get("KEEP"):
            shutil.rmtree(d, ignore_errors=True)


def main():
    seed, runs = int(sys.argv[1]), int(sys.argv[2])
    bad = 0
    with tempfile.TemporaryDirectory(prefix="dropck-seed-") as tmp:
        source = Path(tmp, "source")
        source.mkdir()
        for name in ("a.py", "b.py"):
            (source / name).write_text("".join(f"line {i}\n" for i in range(6)))
        ENV.update(genesis(MOCHI, BIN / "mochid", Path(tmp, "seed"), source))
        for k in range(runs):
            msg = one(seed * 100003 + k, Path(tmp, "seed"))
            if msg:
                bad += 1
                print("FAIL", msg)
                if bad >= 5:
                    break
    print(f"drop_check: {runs} runs, {bad} failures")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
