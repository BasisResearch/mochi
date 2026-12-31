#!/usr/bin/env python3
"""Dirty refresh over a historical base. Private loopback stores only.

Every overlap keeps the workspace's bytes, modes and base, and writes nothing to the
store. A refresh that does go through loses neither side."""
import argparse
import json
from pathlib import Path
import tempfile

from mapped_writer_test import BIN, Fixture, check, files


def exercise(f):
    def command(*args, code=0):
        p = f.start(*args, "--json")
        out = p.communicate(timeout=15)[0]
        check(p.returncode == code, (args, p.returncode, out[:500]))
        return json.loads(out)

    def snapshot(name):
        ws = f.ws(name)
        return ({k: v for k, v in files(ws).items() if not k.startswith(".mochi/conflicts/")},
                {str(p.relative_to(ws)): p.stat().st_mode & 0o111
                 for p in ws.rglob("*") if p.is_file() and ".mochi" not in p.parts})

    def kept(name, code, why=None):
        command("workspace", "status", name)
        before, store = snapshot(name), f.disk()
        reply = command("refresh", name, code=code)
        if why:
            check(why in reply["error"], reply)
        else:
            check(reply["conflicts"], reply)
        check(before == snapshot(name) and store == f.disk(), ("changed on refusal", name, reply))

    with f.serve():
        f.new("setup")
        for path in ("keep", "delete", "mode", "read", "overlap", "mode-conflict"):
            (f.ws("setup") / path).write_bytes(b"before\n")
        command("land", "--agent", "setup", "--intent", "seed paths", "setup")
        for name in ("dirty", "moved-read", "overlap", "prefix", "different-mode", "clean",
                     "alias", "alias-parent"):
            f.new(name)
        dirty = f.ws("dirty")
        origin = int((dirty / ".mochi/base").read_text())
        (dirty / "keep").write_bytes(b"\x00\xffpending\n")
        (dirty / "delete").unlink()
        (dirty / "new").write_bytes(b"unpublished\n")
        (dirty / "mode").chmod(0o755)
        (dirty / ".mochi/reads").write_text("read\n")
        (f.ws("overlap") / "overlap").write_text("mine\n")
        (f.ws("moved-read") / "keep").write_text("pending\n")
        (f.ws("moved-read") / ".mochi/reads").write_text("head.txt\n")
        (f.ws("alias") / "docs").mkdir()
        (f.ws("alias") / "docs/New.md").write_text("unpublished\n")
        (f.ws("alias-parent") / "BRANCH").write_text("unpublished\n")
        folds = (f.ws("alias-parent") / "branch").exists()
        (f.ws("prefix") / "branch").write_text("local file\n")
        (f.ws("different-mode") / "mode-conflict").write_text("local edit\n")
        f.new("later")
        (f.ws("later") / "head.txt").write_text("resolved\n")
        (f.ws("later") / "overlap").write_text("upstream\n")
        (f.ws("later") / "mode-conflict").chmod(0o755)
        (f.ws("later") / "docs").mkdir()
        (f.ws("later") / "docs/new.md").write_text("upstream\n")
        (f.ws("later") / "branch").mkdir()
        (f.ws("later") / "branch/new").write_text("main file\n")
        f.run("land", "--agent", "later", "--intent", "later move", "later")
        f.new("latest")
        head = int((f.ws("latest") / ".mochi/base").read_text())
        check(head > origin, "expected a newer head")
        st = command("workspace", "status", "dirty")
        check(st["changed"] == ["keep"] and st["removed"] == ["delete"] and st["added"] == ["new"], st)
        kept("overlap", 3)
        kept("prefix", 3)
        kept("moved-read", 1, "you read head.txt, which main has changed")
        kept("alias", 3)    # both sides made docs/
        if folds:
            kept("alias-parent", 1, "aliases")
        else:
            check(command("refresh", "alias-parent")["base"] == head, "distinct names did not refresh")
            check((f.ws("alias-parent") / "BRANCH").read_text() == "unpublished\n" and
                  (f.ws("alias-parent") / "branch/new").read_text() == "main file\n", "lost a side")
        check(command("refresh", "clean")["base"] == head, "clean sync failed")
        check((f.ws("clean") / "head.txt").read_bytes() == b"resolved\n", "stale clean side")
        committed = f.disk()
        reply = command("refresh", "dirty")
        check(reply["from"] == origin and reply["base"] == head and not reply["conflicted"], reply)
        check(int((dirty / ".mochi/base").read_text()) == head, "base marker unchanged")
        check((dirty / "head.txt").read_bytes() == b"resolved\n" and
              (dirty / "overlap").read_bytes() == b"upstream\n", "missed upstream edits")
        check((dirty / "keep").read_bytes() == b"\x00\xffpending\n" and
              (dirty / "new").read_bytes() == b"unpublished\n" and
              not (dirty / "delete").exists(), "lost local change")
        check((dirty / "mode-conflict").stat().st_mode & 0o100 and
              (dirty / "branch/new").read_text() == "main file\n", "missing upstream changes")
        check((dirty / "mode").stat().st_mode & 0o100 and
              (dirty / ".mochi/modes").read_bytes() == (f.ws("latest") / ".mochi/modes").read_bytes(),
              "lost executable bit or changed mode baseline")
        check((dirty / ".mochi/reads").read_text() == "read\n", "lost read set")
        check(committed == f.disk(), "refresh appended to the store")
        # One side changed the bytes and the other the mode. Neither may be lost silently.
        path = f.ws("different-mode") / "mode-conflict"
        command("refresh", "different-mode")
        check(path.read_text() == "local edit\n", "refresh lost the edit")
        check(path.stat().st_mode & 0o100, "refresh silently dropped main's executable bit")
        return reply


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mochi", type=Path, default=BIN / "mochi")
    parser.add_argument("--mochid", type=Path, default=BIN / "mochid")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="historical-refresh-") as tmp:
        reply = exercise(Fixture(Path(tmp), args.mochi.resolve(), args.mochid.resolve(), rows=1))
    print("ok: historical refresh", reply)


if __name__ == "__main__":
    main()
