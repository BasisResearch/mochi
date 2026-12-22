#!/usr/bin/env python3
"""Dirty refresh over a resolved historical base. Private loopback stores only."""
import argparse
import json
from pathlib import Path
import tempfile

from mapped_writer_test import BIN, Fixture, check, files


def exercise(f, mapped, baseline):
    def command(*args, code=0):
        p = f.start(*args, "--json")
        out = p.communicate(timeout=15)[0]
        check(p.returncode == code, (args, p.returncode, out[:500]))
        return json.loads(out)

    def snapshot(name):
        ws = f.ws(name)
        return files(ws), {str(p.relative_to(ws)): p.stat().st_mode & 0o111
                           for p in ws.rglob("*") if p.is_file()}

    def rejected(name, why):
        command("workspace", "status", name)
        before, store = snapshot(name), f.disk()
        reply = command("refresh", name, code=1)
        check(why in reply["error"], reply)
        if name == "unresolved" and not baseline:
            check("mochi resolve" in reply["error"] and "head.txt" in reply["error"], reply)
        check(before == snapshot(name) and store == f.disk(), ("changed on refusal", name))

    with f.serve(mapped=mapped):
        f.new("setup")
        for path in ("keep", "delete", "mode", "read", "overlap", "mode-conflict"):
            (f.ws("setup") / path).write_bytes(b"before\n")
        command("land", "--agent", "setup", "--intent", "seed paths", "setup")
        for name in ("one", "two"):
            f.new(name)
            (f.ws(name) / "head.txt").write_text(name + "\n")
        command("land", "--agent", "one", "--intent", "first", "one")
        command("land", "--agent", "two", "--intent", "second", "two", code=3)
        for name in ("unresolved", "dirty", "edited-side", "moved-read", "overlap",
                     "prefix", "different-mode", "clean", "fix", "alias", "alias-parent"):
            f.new(name)
        (f.ws("unresolved") / "extra").write_text("pending\n")
        old = "your base" if baseline else "ambiguous historical"
        rejected("unresolved", old if baseline else "main still has conflicts")
        dirty = f.ws("dirty")
        origin = int((dirty / ".mochi/base").read_text())
        (dirty / "keep").write_bytes(b"\x00\xffpending\n")
        (dirty / "delete").unlink()
        (dirty / "new").write_bytes(b"unpublished\n")
        (dirty / "mode").chmod(0o755)
        (dirty / ".mochi/reads").write_text("read\n")
        (f.ws("edited-side") / "head.txt").write_text("mine\n")
        (f.ws("overlap") / "overlap").write_text("mine\n")
        (f.ws("moved-read") / "keep").write_text("pending\n")
        (f.ws("moved-read") / ".mochi/reads").write_text("head.txt\n")
        (f.ws("alias") / "docs").mkdir()
        (f.ws("alias") / "docs/New.md").write_text("unpublished\n")
        (f.ws("alias-parent") / "BRANCH").write_text("unpublished\n")
        (f.ws("prefix") / "branch").write_text("local file\n")
        (f.ws("different-mode") / "mode-conflict").write_text("local edit\n")
        report = command("conflicts", code=4)
        ids = report["open"]
        check(any(i.startswith("F") for i in ids), report)
        (f.ws("fix") / "head.txt").write_text("resolved\n")
        command("resolve", *ids, "--workspace", "fix", "--intent", "combine sides")
        f.new("later")
        (f.ws("later") / "overlap").write_text("upstream\n")
        (f.ws("later") / "mode-conflict").chmod(0o755)
        (f.ws("later") / "docs").mkdir()
        (f.ws("later") / "docs/new.md").write_text("upstream\n")
        (f.ws("later") / "branch").mkdir()
        (f.ws("later") / "branch/new").write_text("main file\n")
        f.run("land", "--agent", "later", "--intent", "later move", "later")
        f.new("latest")
        head = int((f.ws("latest") / ".mochi/base").read_text())
        check(head > origin, "expected a newer resolved head")
        st = command("workspace", "status", "dirty")
        check(st["base_conflicted"] == ["head.txt"] and st["changed"] == ["keep"]
              and st["removed"] == ["delete"] and st["added"] == ["new"], st)
        rejected("edited-side", old)
        rejected("overlap", old)
        rejected("prefix", old)
        rejected("alias", old)
        rejected("alias-parent", old)
        rejected("different-mode", old)
        rejected("moved-read", old if baseline else "read files main has changed")
        check(command("refresh", "clean")["base"] == head, "clean sync failed")
        check((f.ws("clean") / "head.txt").read_bytes() == b"resolved\n", "stale clean side")
        if baseline:
            rejected("dirty", old)
            return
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
        return reply


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mochi", type=Path, default=BIN / "mochi")
    parser.add_argument("--mochid", type=Path, default=BIN / "mochid")
    parser.add_argument("--baseline", action="store_true", help="expect the old dirty-base refusal")
    args = parser.parse_args()
    replies = []
    for mapped in (True, False):
        with tempfile.TemporaryDirectory(prefix="historical-refresh-") as tmp:
            f = Fixture(Path(tmp), args.mochi.resolve(), args.mochid.resolve())
            replies.append(exercise(f, mapped, args.baseline))
    check(replies[0] == replies[1], replies)
    print("ok: historical refresh, mapped and loaded", replies[0])


if __name__ == "__main__":
    main()
