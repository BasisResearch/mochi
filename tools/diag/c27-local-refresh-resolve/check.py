#!/usr/bin/env python3
"""Complete CLI differential: prepared refresh/resolve versus the old route.

Every command uses private, freshly copied stores, with no daemon or network.
MOCHI_LOCAL_RR=0 retains the previous mapped route in the same executable.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import tempfile


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mochi", type=Path)
    ap.add_argument("out", type=Path)
    args = ap.parse_args()
    binary, out = args.mochi.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_NUM_THREADS="6", MOCHI_AUTO_UPGRADE="0",
               MOCHI_DISK_FLOOR="0", PYTHONDONTWRITEBYTECODE="1")
    for k in ("MOCHI_REMOTE", "MOCHI_TOKEN", "MOCHI_HOT", "MOCHI_MAPPED",
              "MOCHI_FOOTPRINT", "MOCHID_FOOTPRINT", "MOCHI_LOCAL_RR", "MOCHI_LEANFACTS"):
        env.pop(k, None)

    def run(store, words, prepared=False, hot=None, mapped=True):
        e = env.copy()
        if not prepared:
            e["MOCHI_LOCAL_RR"] = "0"
        if hot is not None:
            e["MOCHI_HOT"] = hot
        return subprocess.run([str(binary), *words, "--mapped" if mapped else "--no-mapped"],
                              cwd=store, env=e, capture_output=True, timeout=60)

    def setup(store, words, expected=(0,)):
        q = run(store, words, mapped=False)
        assert q.returncode in expected, (words, q.returncode, q.stdout[-800:], q.stderr[-800:])
        return q

    def workspace(store, name):
        setup(store, ["workspace", "new", name, "--base", "1", "--json"])

    def land(store, name, expected=(0,)):
        return json.loads(setup(store, ["land", "--intent", "private " + name, name, "--json"], expected).stdout)

    def files(root):
        result = {}
        for p in sorted(root.rglob("*")):
            if p.is_file() and p.name not in ("status-cache", "status-basis"):
                result[str(p.relative_to(root))] = (
                    hashlib.sha256(p.read_bytes()).hexdigest(), stat.S_IMODE(p.stat().st_mode))
        return result

    def state(store, q):
        events = []
        p = store/".mochi/events.jsonl"
        if p.exists():
            for line in p.read_text().splitlines():
                if line:
                    event = json.loads(line)
                    event.pop("ts", None)
                    events.append(event)
        return dict(exit=q.returncode, stdout=q.stdout, stderr=q.stderr,
                    store={n: (store/".mochi"/n).read_bytes() for n in ("objects", "log")},
                    workspace=files(store/"ws"), events=events)

    results = []
    with tempfile.TemporaryDirectory(prefix="mochi-local-rr-check-") as tmp:
        top = Path(tmp)
        src = top/"src"
        src.mkdir()
        (src/"f.txt").write_bytes(b"base\nline2\n")
        (src/"g.txt").write_bytes(b"keep g\n")
        (src/"blob").write_bytes(bytes([0, 255, 10, 13, 0]))
        seed = top/"seed"
        seed.mkdir()
        setup(seed, ["init"])
        setup(seed, ["snapshot", "--agent", "setup", str(src)])

        for case in ("refresh-clean", "refresh-no-edit", "refresh-conflict", "refresh-stale-read",
                     "refresh-recreated", "refresh-multihead", "refresh-dirty-no-edit", "refresh-bad-base",
                     "resolve-nonempty", "resolve-empty-side-cache", "resolve-binary", "resolve-bad-id",
                     "resolve-behind", "resolve-retry", "unknown-origin", "forced-history", "forced-native"):
            base = top/("base-"+case)
            shutil.copytree(seed, base)
            if case.startswith("refresh"):
                workspace(base, "work")
                workspace(base, "other")
                if case not in ("refresh-no-edit", "refresh-dirty-no-edit"):
                    (base/"ws/work/g.txt").write_text("real unlanded g edit\n")
                (base/"ws/other/f.txt").write_text("the new head\n")
                if case in ("refresh-conflict", "refresh-recreated"):
                    (base/"ws/work/f.txt").write_text("real unlanded f edit\n")
                if case == "refresh-recreated":
                    (base/"ws/other/f.txt").unlink()
                if case in ("refresh-multihead", "refresh-dirty-no-edit"):
                    workspace(base, "third")
                land(base, "other")
                if case == "refresh-recreated":
                    (base/"ws/other/f.txt").write_text("replacement inode\n")
                    land(base, "other")
                if case == "refresh-multihead":
                    (base/"ws/third/blob").write_bytes(b"changed\x00\xff")
                    land(base, "third")
                if case == "refresh-dirty-no-edit":
                    (base/"ws/third/f.txt").write_text("a second head side\n")
                    land(base, "third", (3,))
                if case == "refresh-stale-read":
                    (base/"ws/work/.mochi/reads").write_text("f.txt\n")
                if case == "refresh-bad-base":
                    (base/"ws/work/.mochi/base").write_text("invalid base!\n")
                words = ["refresh", "work", "--json"]
            else:
                for name in ("alice", "bob"):
                    workspace(base, name)
                (base/"ws/alice/f.txt").write_text("alice's real side\n")
                (base/"ws/bob/f.txt").write_bytes(b"bob's real side\n")
                land(base, "alice")
                bob = land(base, "bob", (3,))
                backup = top/(case+"-setup-backup")
                shutil.copytree(base/"ws/bob", backup)
                setup(base, ["refresh", "bob", "--json"], (0, 3, 4))
                d = subprocess.run(["diff", "-r", "--brief", str(backup), str(base/"ws/bob")], capture_output=True)
                assert d.returncode in (0, 1), d.stderr
                (out/(case+"-setup.diff")).write_bytes(d.stdout)
                if case == "resolve-empty-side-cache":
                    sides = list((base/"ws/bob/.mochi/conflicts").glob("f.txt.*"))
                    assert sides, "the real conflict must have materialized sides"
                    sides[0].write_bytes(b"")
                (base/"ws/bob/f.txt").write_bytes(b"alice\x00bob\xff" if case == "resolve-binary"
                                               else b"alice's real side\nbob's real side\nmerged\n")
                flags = json.loads(setup(base, ["conflicts", "--json"], (4,)).stdout)
                ids = [i["id"] for i in flags["items"] if i["open"]]
                assert any(i.startswith("F") for i in ids) and f'L{bob["change"]}' in ids
                if case == "resolve-bad-id":
                    ids = ["L999999"]
                if case == "resolve-behind":
                    (base/"ws/bob/.mochi/base").write_text("1\n")
                words = ["resolve", *ids, "--workspace", "bob", "--intent", "same resolve", "--json"]
            (base/".mochi/remote").write_text("https://invalid.example/unverified\n" if case in (
                "unknown-origin", "forced-native") else "https://mochi.kirancodes.me\n")
            shutil.rmtree(base/".mochi/footprint", ignore_errors=True)
            (base/".mochi-flags").unlink(missing_ok=True)
            arms = []
            for prepared in (False, True):
                label = "prepared" if prepared else "reference"
                store = top/(case+"-"+label)
                shutil.copytree(base, store)
                backup = top/(case+"-"+label+"-backup")
                shutil.copytree(store/"ws", backup)
                hot = "0" if case == "forced-history" else "1" if case == "forced-native" else None
                q = run(store, words, prepared, hot)
                d = subprocess.run(["diff", "-r", "--brief", str(backup), str(store/"ws")], capture_output=True)
                assert d.returncode in (0, 1), d.stderr
                (out/(case+"-"+label+".diff")).write_bytes(d.stdout)
                if case.startswith("refresh"):
                    assert (backup/"work/g.txt").read_bytes() == (store/"ws/work/g.txt").read_bytes()
                if case == "refresh-recreated":
                    assert (store/"ws/work/f.txt").read_text() == "real unlanded f edit\n"
                if q.returncode == 0 and not case.startswith("refresh"):
                    assert b"bob" in (store/"ws/bob/f.txt").read_bytes()
                if case == "resolve-bad-id":
                    # Nothing written: a refused id must leave the store byte for byte.
                    for n in ("objects", "log"):
                        assert (store/".mochi"/n).read_bytes() == (base/".mochi"/n).read_bytes(), (
                            f"resolve of an unknown id changed .mochi/{n}")
                if case == "resolve-retry":
                    raw = {n: (store/".mochi"/n).read_bytes() for n in ("objects", "log")}
                    q = run(store, words, prepared, hot)
                    assert all((store/".mochi"/n).read_bytes() == data for n, data in raw.items())
                if prepared and case not in ("unknown-origin", "forced-history", "resolve-bad-id"):
                    assert (store/".mochi/footprint/text-index").exists(), "native preparation was bypassed"
                if prepared and case == "resolve-bad-id":
                    # CHANGE 1996 (perf-coord-1221, "Coordinate conflict claims, notify
                    # peers and reconcile closed resolutions against head") refuses an id
                    # that no open conflict has in the coordination step, BEFORE the
                    # mapped tables are prepared. Bisected 1995 (prepares, message
                    # "unknown conflict L999999") against 1996 (does not prepare, message
                    # "unknown: unknown conflict L999999").
                    #
                    # That is better behaviour, not a bypass: there is nothing to read, so
                    # building a text index for a store the command will not read is pure
                    # cost. So this case is excluded from the assertion above and asserted
                    # positively instead -- refused promptly, with a message that names the
                    # id, and with nothing written to the store.
                    assert not (store/".mochi/footprint/text-index").exists(), (
                        "1996 refuses a bad id before preparing; an index here means it "
                        "is preparing again, and the exclusion above should go")
                    said = (q.stdout + q.stderr).decode()
                    assert "unknown conflict" in said and "L999999" in said, said[-400:]
                    assert "mochi conflicts" in said, ("the refusal should say where to "
                                                      "look for the real ids: " + said[-400:])
                (out/(case+"-"+label+".stdout")).write_bytes(q.stdout)
                (out/(case+"-"+label+".stderr")).write_bytes(q.stderr)
                arms.append(state(store, q))
            mismatch = [k for k in arms[0] if arms[0][k] != arms[1][k]]
            result = dict(case=case, exit=arms[0]["exit"], mismatches=mismatch)
            results.append(result)
            print(json.dumps(result), flush=True)
        count = sum(bool(x["mismatches"]) for x in results)
        (out/"report.json").write_text(json.dumps(dict(cases=results, mismatches=count), indent=2)+"\n")
        print("mismatches", count, flush=True)
        return bool(count)


if __name__ == "__main__":
    raise SystemExit(main())
