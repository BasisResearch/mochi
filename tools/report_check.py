#!/usr/bin/env python3
"""Brute-force check of the land report's hunks (spec/Mochi/Impl/Agent/Report.lean).

Random trials: a base file, two agents on the same base that edit it at random
(replace, insert, delete lines), the first lands, the second (which read the
file) lands. Then:

* stale, not conflicted: applying the report's `changed` diff to the second
  agent's file gives exactly main's file (`mochi show`);
* conflicted: applying each `sides` diff to the second agent's side gives
  exactly that side (the head workspace's `.mochi/conflicts/PATH.CHANGE`).

Also checks `mochi refresh`: a third agent on the same base with its own random
edit to another file is refreshed; when it is not refused, its files are main's
plus its edit, and landing it gives the same main as landing it without the
refresh would have.

Usage: tools/report_check.py [TRIALS] [SEED]  (after `lake build mochi`)
"""
import json, os, random, re, shutil, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
MOCHI = os.path.join(HERE, "..", "spec", ".lake", "build", "bin", "mochi")


def run(*args, cwd):
    p = subprocess.run([MOCHI, *args], cwd=cwd, capture_output=True, text=True)
    return p.returncode, p.stdout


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
    os.makedirs(f"{T}/src")
    base = [f"l{i}" for i in range(rng.randint(1, 12))]
    write(f"{T}/src/f.txt", base)
    write(f"{T}/src/g.txt", ["g0", "g1"])
    run("init", cwd=T); run("snapshot", "src", cwd=T)
    for w in "abc":
        assert run("workspace", "new", w, "--base", "1", cwd=T)[0] == 0
    write(f"{T}/ws/a/f.txt", edit(rng, base, "a"))
    write(f"{T}/ws/b/f.txt", edit(rng, base, "b"))
    write(f"{T}/ws/b/.mochi/reads", ["f.txt"])
    write(f"{T}/ws/c/g.txt", edit(rng, ["g0", "g1"], "c"))
    b_file = read(f"{T}/ws/b/f.txt")
    assert run("land", "a", cwd=T)[0] == 0
    code, out = run("land", "b", "--json", cwd=T)
    r = json.loads(out)
    kind = "clean"
    if r["conflicts"]:
        kind = "conflict"
        assert r["sides"], r
        rc, _ = run("workspace", "new", "h", "--base", "head", cwd=T)
        assert rc == 0
        for sd in r["sides"]:
            other = read(f"{T}/ws/h/.mochi/conflicts/f.txt.{sd['change']}")
            mine = read(f"{T}/ws/h/.mochi/conflicts/f.txt.{r['change']}")
            assert apply_diff(mine, sd["diff"]) == other, (mine, sd, other)
    elif r["stale"]:
        kind = "stale"
        main = run("show", "f.txt", cwd=T)[1].split("\n")
        if r["changed"]:
            (ch,) = r["changed"]
            assert apply_diff(b_file, ch["diff"]) == main, (b_file, ch, main)
        else:
            assert b_file == main, (b_file, main)
    # refresh c (its edit is to g.txt), then land it
    code, out = run("refresh", "c", "--json", cwd=T)
    if kind != "conflict":
        assert code == 0, out
        rr = json.loads(out)
        assert read(f"{T}/ws/c/f.txt") == run("show", "f.txt", cwd=T)[1].split("\n")
        assert run("land", "c", cwd=T)[0] == 0
        assert read(f"{T}/ws/c/g.txt") == run("show", "g.txt", cwd=T)[1].split("\n")
    return kind


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    kinds = {}
    for t in range(n):
        T = tempfile.mkdtemp()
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
