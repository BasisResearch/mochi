#!/usr/bin/env python3
"""Protect local edits when the client's filesystem aliases upstream names."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from mapped_writer_test import BIN, Fixture, check, files


def exercise(f, mapped):
    with f.serve(mapped=mapped):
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


def renamed_directory(f, mapped):
    """A case-only rename looks just like a collapsed pair of directories."""
    with f.serve(mapped=mapped):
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


def resolve_probe(f, mapped):
    """A failed internal refresh must leave the original resolve refusal intact."""
    f.env["MOCHI_RESOLVE_RETRY"] = "1"
    with f.serve(mapped=mapped):
        f.new("setup")
        for name in ("a", "b", "c"):
            (f.ws("setup") / name).write_text("seed")
        f.run("land", "--intent", "seed reads", "setup")
        f.new("x")
        f.new("y")
        (f.ws("y") / "b").write_text("peer")
        f.run("land", "--intent", "write b", "y")
        mine = f.ws("x")
        (mine / "a").write_text("mine")
        p = f.start("land", "--intent", "write a", "--read", "b", "x", "--json")
        reply = json.loads(p.communicate(timeout=15)[0])
        check(p.returncode == 3 and reply["change"] == 4, reply)
        f.run("refresh", "x")
        f.new("z")
        (f.ws("z") / "c").write_text("changed")
        (f.ws("z") / "new").write_text("theirs")
        f.run("land", "--intent", "move c", "z")
        (mine / "New").write_bytes(b"mine")
        (mine / "New").chmod(0o755)
        alias = (mine / "new").exists()
        f.run("workspace", "status", "x")
        before, store = files(mine), f.disk()
        r = subprocess.run([f.client, "resolve", "L4", "--workspace", "x", "--read", "b",
                            "--read", "c", "--json", "--intent", "saw b", "--remote", f.url],
                           cwd=f.work, env=f.env, capture_output=True, timeout=20)
        reply = json.loads(r.stdout)
        check(len(f.refresh_lines("x")) == 2, "expected one internal refresh")
        if alias:
            check(r.returncode != 0 and not reply["committed"], reply)
            check(b"aliases" not in r.stderr and b"refreshed to" not in r.stderr,
                  "failed probe leaked its own diagnostic")
            check(files(mine) == before and store == f.disk(), "probe applied a refused plan")
        else:
            check(r.returncode == 0 and reply["resolved"] == ["L4"], reply)
            check((mine / "new").read_text() == "theirs", "missing upstream addition")
            f.new("published")
            published = f.ws("published")
            check((published / "New").read_bytes() == b"mine" and
                  (published / "New").stat().st_mode & 0o100 and
                  (published / "new").read_text() == "theirs",
                  "resolved head differs from the working files or mode")
        check((mine / "New").read_bytes() == b"mine" and (mine / "New").stat().st_mode & 0o100,
              "probe lost local bytes or mode")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mochi", type=Path, default=BIN / "mochi")
    p.add_argument("--mochid", type=Path, default=BIN / "mochid")
    args = p.parse_args()
    for mapped in (True, False):
        with tempfile.TemporaryDirectory(prefix="refresh-alias-") as tmp:
            f = Fixture(Path(tmp), args.mochi.resolve(), args.mochid.resolve())
            alias = exercise(f, mapped)
        for case in (renamed_directory, resolve_probe):
            with tempfile.TemporaryDirectory(prefix="refresh-probe-") as tmp:
                case(Fixture(Path(tmp), args.mochi.resolve(), args.mochid.resolve()), mapped)
        print(f"ok: mapped={mapped}, folding volume={alias}")


if __name__ == "__main__":
    main()
