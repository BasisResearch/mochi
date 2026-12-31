#!/usr/bin/env python3
"""Check local refresh and resolve on private migrated stores."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from fuzz.checked_genesis import genesis
from fuzz.historical_read import histories


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mochi", type=Path)
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    binary, out = args.mochi.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_NUM_THREADS="6", MOCHI_AUTO_UPGRADE="0",
               MOCHI_DISK_FLOOR="0", PYTHONDONTWRITEBYTECODE="1")
    for k in ("MOCHI_REMOTE", "MOCHI_TOKEN", 
              "MOCHI_FOOTPRINT", "MOCHID_FOOTPRINT", "MOCHI_LEANFACTS"):
        env.pop(k, None)

    def run(store, words):
        return subprocess.run([str(binary), *words],
                              cwd=store, env=env, capture_output=True, timeout=120)

    def setup(store, words, expected=(0,)):
        q = run(store, words)
        assert q.returncode in expected, (words, q.returncode, q.stdout[-800:], q.stderr[-800:])
        return q

    def workspace(store, name):
        setup(store, ["workspace", "new", name, "--base", "1", "--json"])

    def land(store, name, expected=(0,)):
        return json.loads(setup(store, ["land", "--intent", "private " + name, name, "--json"], expected).stdout)

    def check_proposal(store, q, case):
        """A refusal leaves a private proposal holding the exact submitted bytes."""
        if case in ("resolve-bad-id", "resolve-behind", "resolve-retry"):
            match = re.fullmatch(rb"private proposal (P-[A-Za-z0-9]{24})  \(mochi proposal show \1\)\n", q.stderr)
            assert match, q.stderr
            handle = match[1].decode()
            def proposal(*words):
                return subprocess.check_output([binary, "proposal", *words], cwd=store, env=env, timeout=20)
            diagnostic = json.loads(proposal("show", handle))
            assert diagnostic.pop("proposal") == handle and diagnostic["evidence"], diagnostic
            assert diagnostic["workspace"] == "worker"
            saved = proposal("file", handle, "a")
            assert saved == (store/"ws/worker/a").read_bytes()

    results = []
    with tempfile.TemporaryDirectory(prefix="mochi-local-rr-check-") as tmp:
        top = Path(tmp)
        src = top/"src"
        src.mkdir()
        (src/"f.txt").write_bytes(b"base\nline2\n")
        (src/"g.txt").write_bytes(b"keep g\n")
        (src/"blob").write_bytes(bytes([0, 255, 10, 13, 0]))
        seed = top/"seed"
        initial = genesis(binary, binary.with_name("mochid"), seed, src)
        archive = top/"archive"
        historical = histories(archive, ("fresh",), binary, env)["fresh"]

        for case in ("refresh-clean", "refresh-no-edit", "refresh-conflict", "refresh-stale-read",
                     "refresh-recreated", "refresh-disjoint-stale", "refresh-dirty-no-edit", "refresh-bad-base",
                     "resolve-nonempty", "resolve-implicit-read", "resolve-binary", "resolve-bad-id",
                     "resolve-behind", "resolve-retry", "unknown-origin", "resolve-no-edits", "resolve-extra-path"):
            base = top/("base-"+case)
            if case.startswith("refresh"):
                env.update(initial)
                shutil.copytree(seed, base)
                workspace(base, "work")
                workspace(base, "other")
                if case not in ("refresh-no-edit", "refresh-dirty-no-edit"):
                    (base/"ws/work/g.txt").write_text("real unlanded g edit\n")
                (base/"ws/other/f.txt").write_text("the new head\n")
                if case in ("refresh-conflict", "refresh-recreated"):
                    (base/"ws/work/f.txt").write_text("real unlanded f edit\n")
                if case == "refresh-recreated":
                    (base/"ws/other/f.txt").unlink()
                if case in ("refresh-disjoint-stale", "refresh-dirty-no-edit"):
                    workspace(base, "third")
                land(base, "other")
                if case == "refresh-recreated":
                    (base/"ws/other/f.txt").write_text("replacement inode\n")
                    land(base, "other")
                if case == "refresh-disjoint-stale":
                    (base/"ws/third/blob").write_bytes(b"changed\x00\xff")
                if case == "refresh-dirty-no-edit":
                    (base/"ws/third/f.txt").write_text("a second head side\n")
                if case in ("refresh-disjoint-stale", "refresh-dirty-no-edit"):
                    paths = [base/".mochi"/n for n in ("objects", "log")]
                    before = [p.read_bytes() for p in paths]
                    denied = setup(base, ["land", "--intent", "stale", "third", "--json"], (1,))
                    assert b"Refresh and retry. Nothing written." in denied.stderr, denied
                    assert b"private proposal P-" in denied.stderr, denied
                    assert before == [p.read_bytes() for p in paths]
                if case == "refresh-stale-read":
                    (base/"ws/work/.mochi/reads").write_text("f.txt\n")
                if case == "refresh-bad-base":
                    (base/"ws/work/.mochi/base").write_text("invalid base!\n")
                words = ["refresh", "work", "--json"]
            else:
                env.update(historical)
                shutil.copytree(archive/"fresh", base)
                worker = base/"ws/worker"
                if case != "resolve-no-edits":
                    (worker/"a").write_bytes(b"alice\x00bob\xff" if case == "resolve-binary" else b"bob edit\n")
                if case == "resolve-extra-path":
                    (worker/"other").write_text("extra\n")
                if case == "resolve-behind":
                    (worker/".mochi/base").write_text("1\n")
                item = "L999999" if case == "resolve-bad-id" else "L3"
                words = ["resolve", item, "--workspace", "worker", "--intent", "same resolve", "--json"]
                if case != "resolve-implicit-read":
                    words += ["--read", "b"]
            (base/".mochi/remote").write_text("https://invalid.example/unverified\n" if case ==
                "unknown-origin" else "https://mochi.kirancodes.me\n")
            shutil.rmtree(base/".mochi/footprint", ignore_errors=True)
            (base/".mochi-flags").unlink(missing_ok=True)
            store = top/case
            shutil.copytree(base, store)
            backup = top/(case+"-backup")
            shutil.copytree(store/"ws", backup)
            q = run(store, words)
            d = subprocess.run(["diff", "-r", "--brief", str(backup), str(store/"ws")], capture_output=True)
            assert d.returncode in (0, 1), d.stderr
            (out/(case+".diff")).write_bytes(d.stdout)
            if case.startswith("refresh"):
                assert (backup/"work/g.txt").read_bytes() == (store/"ws/work/g.txt").read_bytes()
            if case in ("refresh-conflict","refresh-stale-read"):
                assert q.returncode == (3 if case == "refresh-conflict" else 1), q
                assert b"fresh workspace based on head" in q.stdout + q.stderr, q
            if case == "refresh-recreated":
                assert (store/"ws/work/f.txt").read_text() == "real unlanded f edit\n"
            if case in ("resolve-nonempty","resolve-no-edits","resolve-retry","resolve-extra-path","resolve-binary"):
                assert q.returncode == 0, (case, q)
            if case == "resolve-implicit-read":
                # The coordinator expands the named stale item into a read of b.
                assert q.returncode == 0, q
                reply = json.loads(q.stdout)
                assert "b" in reply["reads"] and reply["resolved"] == ["L3"], reply
            if case == "resolve-bad-id":
                assert q.returncode != 0, (case, q)
            if q.returncode == 0 and not case.startswith("refresh") and case != "resolve-no-edits":
                assert b"bob" in (store/"ws/worker/a").read_bytes()
            if case == "resolve-bad-id":
                # Nothing written: a refused id must leave the store byte for byte.
                for n in ("objects", "log"):
                    assert (store/".mochi"/n).read_bytes() == (base/".mochi"/n).read_bytes(), (
                        f"resolve of an unknown id changed .mochi/{n}")
            if case == "resolve-retry":
                raw = {n: (store/".mochi"/n).read_bytes() for n in ("objects", "log")}
                q = run(store, words)
                assert all((store/".mochi"/n).read_bytes() == data for n, data in raw.items())
            if case == "resolve-bad-id":
                said = (q.stdout + q.stderr).decode()
                assert "unknown conflict" in said and "L999999" in said, said[-400:]
                assert "mochi conflicts" in said, ("the refusal should say where to "
                                                  "look for the real ids: " + said[-400:])
            (out/(case+".stdout")).write_bytes(q.stdout)
            (out/(case+".stderr")).write_bytes(q.stderr)
            check_proposal(store, q, case)
            results.append(dict(case=case, exit=q.returncode))
            print(json.dumps(results[-1]), flush=True)
        (out/"report.json").write_text(json.dumps(results, indent=2)+"\n")


if __name__ == "__main__":
    main()
