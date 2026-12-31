#!/usr/bin/env python3
"""Protect local edits when the client's filesystem aliases upstream names."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from mapped_writer_test import BIN, Fixture, check, files


def exercise(f):
    with f.serve():
        f.new("setup")
        (f.ws("setup") / "docs").mkdir()
        (f.ws("setup") / "docs/a.txt").write_bytes(b"base")
        f.run("land", "--intent", "seed shared directory", "setup")
        f.new("mine")
        f.new("publisher")
        mine = f.ws("mine")
        peer = f.ws("publisher")
        edit = mine / "docs/New.md"
        edit.write_bytes(b"local\x00edit")
        edit.chmod(0o755)
        (mine / ".mochi/reads").write_bytes(b"head.txt\n")
        (peer / "docs/new.md").write_bytes(b"upstream")
        (peer / "a.txt").write_bytes(b"earlier write")
        f.run("land", "--intent", "publish differently spelled path", "publisher")
        f.run("workspace", "status", "mine")
        before, stored = files(mine), f.disk()
        alias = (mine / "docs/new.md").exists()
        out = f.run("refresh", "mine", "--json",
                    failure="aliases an existing workspace entry" if alias else None)
        reply = json.loads(out)
        check(reply["exit"] == int(alias) and reply["ok"] != alias, reply)
        if alias:
            check(files(mine) == before, "client partially applied a refused plan")
        else:
            check((mine / "docs/new.md").read_bytes() == b"upstream" and
                  (mine / "a.txt").read_bytes() == b"earlier write" and
                  int((mine / ".mochi/base").read_text()) == 3, "missing distinct upstream files")
        check(edit.read_bytes() == b"local\x00edit" and edit.stat().st_mode & 0o100,
              "lost the local edit or mode")
        check((mine / ".mochi/reads").read_bytes() == b"head.txt\n", "lost the read set")
        check(stored == f.disk(), "refresh changed the single-head store")
        return alias


def renamed_directory(f):
    """A case-only rename looks just like a collapsed pair of directories."""
    with f.serve():
        f.new("setup")
        d = f.ws("setup") / "lower"
        d.mkdir()
        (d / "name").write_text("one")
        f.run("land", "--intent", "seed directory", "setup")
        f.new("mine")
        mine = f.ws("mine")
        (mine / "lower").rename(mine / "Lower")
        alias = (mine / "lower/name").exists()
        f.new("peer")
        f.land("peer", "peer edit")
        r = subprocess.run([f.client, "refresh", "mine", "--json", "--remote", f.url],
                           cwd=f.work, env=f.env, capture_output=True, timeout=15)
        check(r.returncode == 0 and json.loads(r.stdout)["base"] == 3, r)
        check((b"Landing from this checkout can revert" in r.stderr) == alias, r)
        check((mine / "Lower/name").read_text() == "one", "lost renamed file")
        check((mine / "head.txt").read_text() == "peer edit", "lost peer edit")


def stale_read(f):
    """A landing whose read moved is refused; reviewing it beside a new upstream file whose
    name may alias a local one must not lose either."""
    with f.serve():
        f.new("setup")
        for name in ("a", "b"):
            (f.ws("setup") / name).write_text("seed")
        f.run("land", "--intent", "seed reads", "setup")
        f.new("x")
        f.new("y")
        (f.ws("y") / "b").write_text("peer")
        (f.ws("y") / "new").write_text("theirs")
        f.run("land", "--intent", "write b", "y")
        mine = f.ws("x")
        (mine / "a").write_text("mine")
        (mine / "New").write_bytes(b"mine")
        (mine / "New").chmod(0o755)
        alias = (mine / "new").exists()
        before, store = files(mine), f.disk()
        p = f.start("land", "--intent", "write a", "--read", "b", "x")
        out = p.communicate(timeout=15)[0]
        check(p.returncode == 1 and b"private proposal " in out, out)
        check(store == f.disk(), "a refused landing changed the store")
        after = files(mine)
        check({k: v for k, v in after.items() if not k.startswith(".mochi/")} ==
              {k: v for k, v in before.items() if not k.startswith(".mochi/")},
              "a refused landing changed the working files")
        f.new("z")
        z = f.ws("z")
        (z / "a").write_text("mine")
        if not alias:
            (z / "New").write_bytes(b"mine")
            (z / "New").chmod(0o755)
        f.run("land", "--intent", "reviewed", "--read", "b", "z")
        f.new("published")
        published = f.ws("published")
        check((published / "new").read_text() == "theirs" and
              (published / "a").read_text() == "mine", "review lost a side")
        check(alias or ((published / "New").read_bytes() == b"mine" and
                        (published / "New").stat().st_mode & 0o100), "review lost bytes or mode")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mochi", type=Path, default=BIN / "mochi")
    p.add_argument("--mochid", type=Path, default=BIN / "mochid")
    args = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="refresh-alias-") as tmp:
        f = Fixture(Path(tmp), args.mochi.resolve(), args.mochid.resolve(), rows=1)
        alias = exercise(f)
    for case in (renamed_directory, stale_read):
        with tempfile.TemporaryDirectory(prefix="refresh-probe-") as tmp:
            case(Fixture(Path(tmp), args.mochi.resolve(), args.mochid.resolve(), rows=1))
    print(f"ok: folding volume={alias}")


if __name__ == "__main__":
    main()
