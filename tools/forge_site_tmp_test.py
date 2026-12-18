#!/usr/bin/env python3
"""`forge_site.gather` leaves no answer file behind, on every path.

`gather` writes `mochi forge site --lines`' answer to TMPDIR/site-PID-NAME.jsonl and its
caller reads the diff lines from there one at a time, so the file lives as long as the
block that reads it -- about 1 GB of it for a large project. On the server TMPDIR is a
63 GB RAM disk, and files leaked by builds that did not reach their `os.remove` filled
it, after which the statement checker refused its checkout. So the file's removal is a
property of `gather` itself, not of any one caller, and this checks it on every ending a
build has: the block returns, the block raises, `mochi forge site` fails inside `gather`,
the builder is killed with SIGTERM (`mochi-mirror@NAME.service` is a `Type=oneshot`
unit, so systemd sends SIGTERM when its start timeout expires), and someone interrupts it
with SIGINT. Only the third of those removed the file before this test.

Each case runs in a child of this script with its own empty FORGE_TMP, and the parent
reads the directory after the child is gone. The child stubs `forge_site.run_mochi` with
a three-change answer, since what is under test is the file's lifetime, not the answer:
that keeps the test independent of a built `mochi` and of any store.

Usage: python3 tools/forge_site_tmp_test.py
"""
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent.parent
HERE = Path(__file__).resolve()

# the small fixture: one site answer, as `mochi forge site --lines` prints it
HEAD = {
    "bundle": {
        "changes": [{"change": n, "agent": "tester", "landed": True} for n in (1, 2, 3)],
        "files": [["README.md"], ["a", "b.lean"]],
        "conflicts": [],
        "blames": [{"path": "README.md",
                    "hunks": [{"lines": [{"text": "A small fixture. Nothing more."}]}]}],
        "dirs": [{"dir": "a", "entries": ["b.lean"]}],
    },
    "landings": None,
    "conflictSides": [],
    "obligations": [],
    "progress": {"proved": 1, "open": 0},
    "decls": [{"path": ["a", "b.lean"], "name": "b_eq", "kind": "theorem",
               "line": 3, "sorry": False, "uses": []}],
}
DIFFS = [{"change": n, "files": [{"path": ["a", "b.lean"], "hunks": []}]} for n in (1, 2, 3)]
RAWS = {"raws": [{"path": ["README.md"], "raw": [65, 10]},
                 {"path": ["a", "b.lean"], "raw": [66, 10]}]}
HISTORIES = {"histories": [{"path": ["README.md"], "changes": [1]},
                           {"path": ["a", "b.lean"], "changes": [2, 3]}]}
NAME = "fixture"


def glob_tmp(tmpdir):
    return sorted(p.name for p in Path(tmpdir).glob("site-*.jsonl"))


# ---------------------------------------------------------------- the child

def child(mode):
    """One build ending, in a process of its own. Stubs the mochi calls, then ends `mode`-ly."""
    sys.path.insert(0, str(ROOT / "tools"))
    import forge_site

    class Result:
        def __init__(self, stdout="", returncode=0):
            self.stdout, self.stderr, self.returncode = stdout, "", returncode

    def run_mochi(args, **kw):
        if mode == "site-fails":
            return Result(returncode=1)
        if "stdout" in kw:                   # `site --lines` into gather's answer file
            out = kw["stdout"]
            for row in [HEAD, *DIFFS]:
                out.write((json.dumps(row) + "\n").encode("utf-8"))
            return Result()
        q = args[1]                          # `raws` or `histories-path`
        return Result(stdout=json.dumps(RAWS if q == "raws" else HISTORIES))

    forge_site.run_mochi = run_mochi

    with forge_site.gather(".", NAME) as got:
        held = os.path.join(forge_site.TMPDIR, f"site-{os.getpid()}-{NAME}.jsonl")
        assert os.path.exists(held), f"gather wrote no answer file at {held}"
        assert [cid for cid, _ in got["diffs"].items()] == ["1", "2", "3"], "diffs not readable"
        if mode == "raises":
            raise RuntimeError("the build failed after gather returned")
        if mode in ("killed", "interrupted"):
            print("ready", flush=True)       # the parent signals us inside the block
            time.sleep(120)
    assert mode == "returns", mode


# --------------------------------------------------------------- the parent

def run_case(mode):
    """Run one child with an empty FORGE_TMP; give back its exit status and what it left."""
    with tempfile.TemporaryDirectory(prefix="forge-site-tmp-test-") as tmpdir:
        env = dict(os.environ, FORGE_TMP=tmpdir, PYTHONDONTWRITEBYTECODE="1")
        kid = subprocess.Popen([sys.executable, str(HERE), "--child", mode], env=env,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if mode in ("killed", "interrupted"):
            assert kid.stdout.readline().strip() == "ready", "the child never entered the block"
            # it is inside the block now, so its answer file is there to leak
            assert glob_tmp(tmpdir), "the child held no answer file to lose"
            kid.send_signal(signal.SIGTERM if mode == "killed" else signal.SIGINT)
        out, err = kid.communicate(timeout=120)
        return kid.returncode, glob_tmp(tmpdir), out, err


def main():
    # want_code None means only "not 0": SIGINT keeps Python's own handler, and which status a
    # KeyboardInterrupt out of main gives has varied between Pythons
    cases = [("returns", 0, "the block returned"),
             ("raises", 1, "the block raised"),
             ("site-fails", 1, "`mochi forge site` failed inside gather"),
             ("killed", -signal.SIGTERM, "the builder was killed with SIGTERM"),
             ("interrupted", None, "the build was interrupted with SIGINT")]
    for mode, want_code, what in cases:
        code, left, out, err = run_case(mode)
        assert not left, (mode, "left behind", left, out, err)
        if want_code is None:
            assert code != 0, (mode, "exit", code, out, err)
        else:
            assert code == want_code, (mode, "exit", code, want_code, out, err)
        print(f"{what}: no site-*.jsonl left, exit {code}")
    print(f"forge_site.gather: {len(cases)} endings, 0 answer files left behind")


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "--child":
        child(sys.argv[2])
    else:
        main()
