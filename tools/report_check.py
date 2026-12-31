#!/usr/bin/env python3
"""Brute-force check of the land report's hunks (spec/Mochi/Impl/Agent/Report.lean).

Random trials: a base file, two agents on the same base that edit it at random
(replace, insert, delete lines), the first lands, the second (which read the
file) is refused. Its private proposal holds exactly its file, main and its
workspace are unchanged, and applying each diff `mochi refresh` reports to its
file gives exactly main's file.

Also checks `mochi refresh`: a third agent on the same base with its own random
edit to another file is refreshed; when it is not refused, its files are main's
plus its edit, and landing it gives the same main as landing it without the
refresh would have.

Usage: tools/report_check.py [TRIALS] [SEED]  (after `lake build mochi`)
"""
import json, os, random, re, shutil, subprocess, sys, tempfile
from pathlib import Path
from fuzz.checked_genesis import genesis

HERE = os.path.dirname(os.path.abspath(__file__))
MOCHI = os.path.join(HERE, "..", "spec", ".lake", "build", "bin", "mochi")


ENV = dict(os.environ, MOCHI_DISK_FLOOR="0", MOCHI_AUTO_UPGRADE="0")


def run(*args, cwd):
    p = subprocess.run([MOCHI, *args], cwd=cwd, env=ENV, capture_output=True, text=True)
    return p.returncode, p.stdout + (p.stderr if p.returncode == 1 else "")


def apply_diff(old, diff):
    """Apply the report's unified hunks (`@@ -OLD +NEW @@`, then ' ', '-', '+'
    lines) to the lines `old`. Every context and removed line must match."""
    out, i = [], 0  # i: index into old
    lines = diff.split("\n") if diff else []
    k = 0
    while k < len(lines):
        m = re.match(r"^@@ -(\d+) \+(\d+) @@$", lines[k])
        if not m:
            if lines[k].startswith("..."):
                raise ValueError("diff was capped")
            raise ValueError(f"bad hunk header: {lines[k]!r}")
        start = int(m.group(1)) - 1
        assert start >= i, (start, i)
        out += old[i:start]
        i = start
        k += 1
        while k < len(lines) and not lines[k].startswith("@@"):
            t, body = lines[k][:1], lines[k][1:]
            if t == " ":
                assert old[i] == body, (i, old[i], body)
                out.append(body); i += 1
            elif t == "-":
                assert old[i] == body, (i, old[i], body)
                i += 1
            elif t == "+":
                out.append(body)
            else:
                raise ValueError(f"bad diff line {lines[k]!r}")
            k += 1
    return out + old[i:]


def edit(rng, lines, tag):
    ls = list(lines)
    for _ in range(rng.randint(1, 3)):
        op = rng.choice("rid")
        if op == "r" and ls:
            ls[rng.randrange(len(ls))] = f"{tag}{rng.randint(0, 99)}"
        elif op == "i":
            ls.insert(rng.randint(0, len(ls)), f"{tag}{rng.randint(0, 99)}")
        elif op == "d" and len(ls) > 1:
            del ls[rng.randrange(len(ls))]
    return ls


def write(path, lines):
    with open(path, "w") as f:
        f.write("\n".join(lines) + "\n")


def read(path):
    with open(path) as f:
        return f.read().split("\n")


def trial(rng, T):
    base = [f"l{i}" for i in range(rng.randint(1, 12))]
    # Every trial starts from a copy of one checked store. Its own base is change 2.
    assert run("workspace", "new", "base", "--base", "head", cwd=T)[0] == 0
    write(f"{T}/ws/base/f.txt", base)
    assert run("land", "base", cwd=T)[0] == 0
    for w in "abc":
        assert run("workspace", "new", w, "--base", "head", cwd=T)[0] == 0
    write(f"{T}/ws/a/f.txt", edit(rng, base, "a"))
    write(f"{T}/ws/b/f.txt", edit(rng, base, "b"))
    write(f"{T}/ws/b/.mochi/reads", ["f.txt"])
    write(f"{T}/ws/c/g.txt", edit(rng, ["g0", "g1"], "c"))
    b_file = read(f"{T}/ws/b/f.txt")
    assert run("land", "a", cwd=T)[0] == 0
    main = read(f"{T}/ws/a/f.txt")
    store = [open(f"{T}/.mochi/{n}", "rb").read() for n in ("objects", "log")]
    code, out = run("land", "b", cwd=T)
    kind = "agreed" if b_file == main else "refused"
    if code == 0:
        # only an edit that changes nothing on main may pass
        assert run("show", "f.txt", cwd=T)[1].split("\n") == main == b_file, (b_file, main)
    else:
        assert code == 1 and "private proposal " in out, (code, out)
        key = out.split("private proposal ", 1)[1].split()[0]
        assert run("proposal", "file", key, "f.txt", cwd=T) == (0, "\n".join(b_file))
        assert store == [open(f"{T}/.mochi/{n}", "rb").read() for n in ("objects", "log")]
        assert run("show", "f.txt", cwd=T)[1].split("\n") == main
        code, out = run("refresh", "b", "--json", cwd=T)
        assert read(f"{T}/ws/b/f.txt") == b_file, "a refused refresh changed the edit"
        if code == 3:
            kind = "conflict"
            r = json.loads(out)
            assert r["conflicts"] == ["f.txt"] and r["sides"], r
            for sd in r["sides"]:
                assert apply_diff(b_file, sd["diff"]) == main, (b_file, sd, main)
        else:
            # nothing overlaps: a or b left the file as it was, or both wrote the same bytes
            assert code == 1 or base + [""] in (main, b_file) or b_file == main, (code, out)
    # refresh c (its edit is to g.txt), then land it
    code, out = run("refresh", "c", "--json", cwd=T)
    assert code == 0, out
    assert read(f"{T}/ws/c/f.txt") == run("show", "f.txt", cwd=T)[1].split("\n")
    assert run("land", "c", cwd=T)[0] == 0
    assert read(f"{T}/ws/c/g.txt") == run("show", "g.txt", cwd=T)[1].split("\n")
    return kind


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    kinds = {}
    seed = tempfile.TemporaryDirectory()
    src, store = Path(seed.name) / "src", Path(seed.name) / "store"
    src.mkdir()
    write(src / "f.txt", ["seed"])
    write(src / "g.txt", ["g0", "g1"])
    ENV.update(genesis(MOCHI, Path(MOCHI).with_name("mochid"), store, src))
    for t in range(n):
        T = tempfile.mkdtemp()
        shutil.copytree(store / ".mochi", f"{T}/.mochi")
        try:
            k = trial(rng, T)
            kinds[k] = kinds.get(k, 0) + 1
        except Exception:
            print(f"trial {t} failed in {T}")
            raise
        finally:
            if os.path.isdir(T) and "KEEP" not in os.environ:
                shutil.rmtree(T)
    print(f"report_check: {n} trials ok {kinds}")


if __name__ == "__main__":
    main()
