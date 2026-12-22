#!/usr/bin/env python3
"""`mochi next` on real replies from private throwaway stores.

Each scenario runs the commands `next` prints, as printed, until nothing is
open, so a wrong id, workspace or order fails here. Also checked on every reply:
the exit code is the reply's, two runs print the same bytes, ids are complete,
the witness cut is exact, and the directory it runs in stays empty.

Usage: tools/next_action_test.py [--mochi BIN]
"""
import argparse, json, os, shlex, subprocess as sp, tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ENV = {k: v for k, v in os.environ.items() if not k.startswith("MOCHI_")}
ENV.update(MOCHI_TELEMETRY="0", MOCHI_AUTO_UPGRADE="0", MOCHI_DISK_FLOOR="0")


class Store:
    def __init__(self, exe, root, files):
        self.exe, self.root = exe, Path(root)
        (self.root / "store").mkdir(); (self.root / "empty").mkdir()
        self.cwd = self.root / "store"
        (self.root / "seed").mkdir()
        for name, text in files.items():
            (self.root / "seed" / name).write_text(text)
        for args in (["init"], ["snapshot", "--agent", "setup", str(self.root / "seed")]):
            sp.run([exe, *args], cwd=self.cwd, env=ENV, check=True, capture_output=True)

    def raw(self, *args):
        return sp.run([self.exe, *args], cwd=self.cwd, env=ENV, capture_output=True, timeout=60)

    def next(self, reply, *args):
        runs = [sp.run([self.exe, "next", *args], cwd=self.root / "empty", env=ENV, input=reply.stdout,
                       capture_output=True, timeout=60) for _ in range(2)]
        assert runs[0].stdout == runs[1].stdout, "not deterministic"
        assert not list((self.root / "empty").iterdir()), "next wrote a file"
        out = json.loads(runs[0].stdout)
        full = json.loads(reply.stdout)
        assert runs[0].returncode == reply.returncode == out["exit"], (reply.stdout, runs[0])
        limit = int(args[args.index("--limit") + 1]) if "--limit" in args else 5
        assert len(out["witnesses"]) <= limit, out
        assert out["omitted_witnesses"] == 0 or len(out["witnesses"]) == limit, out
        if "items" in full:
            assert out["open"] == full["open"], (out, full)
        return out

    def ws(self, name):
        assert self.raw("workspace", "new", name, "--base", "head", "--json").returncode == 0
        return self.cwd / "ws" / name

    def run(self, command):
        words = shlex.split(command)
        assert words[0] == "mochi", command
        return self.raw(*words[1:])

    def closed(self):
        r = self.raw("conflicts", "--json")
        assert r.returncode == 0, r.stdout
        out = self.next(r)
        assert out["next"] == [] and out["open"] == [], out


def stale(s):
    a, b = s.ws("a"), s.ws("b")
    (a / "f").write_text("one\nTWO\nthree\n")
    (b / "g").write_text("mine\n"); (b / ".mochi/reads").write_text("f\n")
    assert s.next(s.raw("land", "a", "--json"))["next"] == []
    r = s.raw("land", "b", "--json")
    assert r.returncode == 3, r.stdout
    out = s.next(r)
    assert out["ids"] == [f"L{json.loads(r.stdout)['change']}"], out
    kinds = {w["kind"] for w in out["witnesses"]}
    assert "stale" in kinds and any("f" in w.get("paths", []) for w in out["witnesses"]), out
    # the same landing from the list, by another workspace
    listed = s.next(s.raw("conflicts", "--json"), "--workspace", "b")
    assert listed["ids"] == out["ids"] and listed["next"][-1] == out["next"][-1], listed
    for c in out["next"]:
        r = s.run(c)
        assert r.returncode == 0, (c, r.stdout, r.stderr)
    s.closed()


def conflict(s):
    a, b = s.ws("a"), s.ws("b")
    for name in ("f", "g"):
        (a / name).write_text("a\n"); (b / name).write_text("b\n")
    assert s.raw("land", "a", "--json").returncode == 0
    r = s.raw("land", "b", "--json")
    assert r.returncode == 3, r.stdout
    out = s.next(r)
    assert {w["path"] for w in out["witnesses"] if w["kind"] == "side"} == {"f", "g"}, out
    # the list alone names the whole group
    listed = s.next(s.raw("conflicts", "--json"), "--workspace", "b", "--limit", "1")
    assert len(listed["ids"]) == 3 and listed["omitted_witnesses"] > 0, listed
    claim, refresh = out["next"]
    claimed = s.run(claim)
    assert claimed.returncode == 0, claimed.stdout
    after = s.next(claimed)
    assert sorted(after["ids"]) == sorted(listed["ids"]), (after, listed)
    assert after["next"][0] == refresh, after
    # another worker is told to wait
    s.ws("c")
    other = s.raw("conflict", "claim", after["ids"][0], "--workspace", "c", "--json")
    assert other.returncode == 6 and " wait " in s.next(other, "--workspace", "c")["next"][0]
    r = s.run(refresh)
    assert r.returncode == 0, r.stdout
    assert s.next(r)["next"], r.stdout
    for name in ("f", "g"):
        (b / name).write_text("a\nb\n")
    r = s.run(after["next"][1])
    assert r.returncode == 0, (r.stdout, r.stderr)
    assert s.next(r)["next"] == []
    s.closed()
    for name in ("f", "g"):
        assert s.raw("show", name).stdout == b"a\nb\n"


def other(s):
    a = s.ws("a")
    r = s.raw("workspace", "status", "a", "--json")
    assert s.next(r)["next"] == [], r.stdout
    (a / "f").write_text("x\n")
    out = s.next(s.raw("workspace", "status", "a", "--json"))
    assert out["next"] == ["mochi land a --json"] and out["witnesses"] == [{"kind": "changed", "path": "f"}], out
    r = s.raw("land", "nowhere", "--json")
    out = s.next(r)
    assert out["next"] == [] and out["error"] == json.loads(r.stdout)["error"], out
    for data, args, code in ((b"", [], 1), (b"plain text\n", [], 1), (b"{}", [], 1), (b'{"ok": true}', [], 1),
                             (b"{}", ["--limit", "51"], 2), (b"{}", ["--limit"], 2), (b"{}", ["--workspace", "a;b"], 2)):
        p = sp.run([s.exe, "next", *args], cwd=s.root / "empty", env=ENV, input=data, capture_output=True, timeout=60)
        assert p.returncode == code and (code == 2 or not json.loads(p.stdout)["ok"]), (data, args, p)
    # long strings and many rows: no stack use per character
    big = {"ok": True, "workspace": "a", "change": 9, "flags": ["stale"], "exit": 3,
           "stale": [{"change": i, "workspace": "w", "paths": ["p"]} for i in range(20000)],
           "changed": [{"path": "f", "diff": "@@ -1 +1 @@\n-" + "x\\\"" * 1500000}]}
    p = sp.CompletedProcess([], 3, json.dumps(big, separators=(",", ":"), ensure_ascii=False)
                            .replace("\\n", "\\u000a").encode())
    out = s.next(p)
    assert out["ids"] == ["L9"] and out["omitted_witnesses"] == 19996, out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mochi", default=str(ROOT / "spec/.lake/build/bin/mochi"))
    exe = os.path.abspath(ap.parse_args().mochi)
    for case in (stale, conflict, other):
        with tempfile.TemporaryDirectory() as tmp:
            case(Store(exe, tmp, {"f": "one\ntwo\nthree\n", "g": "g\n"}))
        print("ok", case.__name__)


if __name__ == "__main__":
    main()
