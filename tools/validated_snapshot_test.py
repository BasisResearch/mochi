#!/usr/bin/env python3
"""Tests for tools/validated_snapshot.py on private temporary stores.

    python3 tools/validated_snapshot_test.py --unit   # no binary needed
    python3 tools/validated_snapshot_test.py          # also needs: cd spec && lake build mochi
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
import validated_snapshot as vs
from fuzz.checked_genesis import genesis

TOOL = Path(vs.__file__).resolve()
SH = "/bin/sh"


def refused(needle, action, *args):
    try:
        action(*args)
    except vs.Refused as error:
        assert needle in str(error), (needle, str(error))
    else:
        raise AssertionError(f"not refused: {needle}")


def log(*rows):
    return json.dumps({"changes": [dict(id=n, deps=deps, writes=[["f", str(n)]], agent="a", intent="i", landed=landed)
                                   for n, deps, landed in rows]})


def write_policy(path, *scripts, **extra):
    checks = [dict(name=f"check-{i}", argv=[SH, "-c", script], timeout_sec=20) for i, script in enumerate(scripts)]
    path.write_text(json.dumps(dict(dict(format=1, checks=checks), **extra)))
    return path


def unit_history():
    # 1 <- 2, 1 <- 3, and 4 joins them. 3 omits 2 although it landed later.
    rows = vs.landed_rows(log((1, [], True), (2, [1], True), (3, [1], True), (4, [2, 3], True), (5, [4], False)))
    assert sorted(rows) == [1, 2, 3, 4], "an unlanded change is not part of main"
    assert [n for n in rows if vs.integrates_all(rows, n)] == [1, 2, 4]
    assert vs.frontier(rows) == [4]
    fork = {n: rows[n] for n in (1, 2, 3)}
    assert vs.frontier(fork) == [2, 3]
    # Later landings do not disturb the digest; a change in the past does.
    assert vs.history_digest(fork, 2) == vs.history_digest(rows, 2)
    other = dict(rows)
    other[1] = dict(rows[1], intent="rewritten")
    assert vs.history_digest(other, 2) != vs.history_digest(rows, 2)
    refused("malformed", vs.landed_rows, log((1, [2], True), (2, [], True)))
    refused("no landed changes", vs.landed_rows, log((1, [], False)))


def unit_policy(root):
    path = write_policy(root / "policy.json", "true")
    policy = vs.load_policy(path)
    digest = vs.policy_digest(policy)
    assert digest == vs.policy_digest(vs.load_policy(path))
    assert digest != vs.policy_digest(vs.load_policy(write_policy(path, "true", "true")))
    assert digest != vs.policy_digest(vs.load_policy(write_policy(path, "true", env={"X": "1"})))
    tool = root / "tool"
    tool.write_text("#!/bin/sh\n")
    tool.chmod(0o755)
    policy = vs.load_policy(write_policy(path, "true", tools=[str(tool)]))
    before = vs.policy_digest(policy)
    tool.write_text("#!/bin/sh\nexit 1\n")
    assert vs.policy_digest(policy) != before, "a changed executable must make evidence stale"
    good = dict(name="a", argv=["true"], timeout_sec=1)
    for bad, why in (({"format": 2, "checks": [good]}, "format"), ({"format": 1, "checks": []}, "no checks"),
                     ({"format": 1, "checks": [good, good]}, "unique"),
                     ({"format": 1, "checks": [good], "skip": 1}, "unknown fields"),
                     ({"format": 1, "checks": [dict(good, timeout_sec=0)]}, "timeout_sec"),
                     ({"format": 1, "checks": [dict(good, argv=[])]}, "argv")):
        path.write_text(json.dumps(bad))
        refused(why, vs.load_policy, path)
    path.write_text('{"format":1,"format":1,"checks":[]}')
    refused("duplicate key", vs.load_policy, path)
    refused("cannot use ..", vs.executable, policy, "../outside")
    refused("not found", vs.executable, policy, "no-such-required-tool")


def unit_record():
    policy = dict(format=1, checks=[dict(name="a"), dict(name="b")])
    passed = [dict(name=n, exit=0, timeout=False) for n in ("a", "b")]
    good = dict(format=1, at=3, status="passed", policy="p", state="0" * 64, history="1" * 64, checks=passed)
    vs.require_record(good, 3, policy, "p")
    for change, why in ((dict(at=4), "another change"), (dict(at=True), "another change"),
                        (dict(policy="q"), "stale"), (dict(status="checking"), "did not complete"),
                        (dict(status="failed"), "did not complete"), (dict(state=None), "partial"),
                        (dict(history="x"), "partial"), (dict(checks=passed[:1]), "partial"),
                        (dict(checks=passed[::-1]), "partial"), (dict(checks=passed + passed), "partial"),
                        (dict(checks=[passed[0], dict(passed[1], exit=1)]), "failed"),
                        (dict(checks=[passed[0], dict(passed[1], exit=False)]), "failed"),
                        (dict(checks=[passed[0], dict(passed[1], timeout=True)]), "failed"),
                        (dict(format=2), "format")):
        refused(why, vs.require_record, dict(good, **change), 3, policy, "p")
    refused("format", vs.require_record, [], 3, policy, "p")


def unit_files(root):
    tree = root / "tree"
    (tree / "d/.lake").mkdir(parents=True)
    (tree / "a").write_text("a")
    (tree / "d/.lake/out").write_text("derived")
    (tree / "link").symlink_to("a")
    (tree / "dirlink").symlink_to("d")
    seen = [vs.manifest(tree)]
    assert set(seen[0]) == {"a", "link", "dirlink"}
    (tree / "a").chmod(0o755)
    seen.append(vs.manifest(tree))
    (tree / "link").unlink()
    (tree / "link").symlink_to("d")
    seen.append(vs.manifest(tree))
    (tree / "a").rename(tree / "b")
    seen.append(vs.manifest(tree))
    assert len({vs.state_digest(m) for m in seen}) == 4, "mode, link target and path all count"

    store = root / "evidence"
    store.mkdir(mode=0o700)
    vs.write_record(store, 1, {"at": 1})
    vs.trusted_dir(store)
    assert json.loads(vs.read_record(store / "1.json")) == {"at": 1}
    assert os.listdir(store) == ["1.json"]
    (store / "2.json").symlink_to(store / "1.json")
    refused("cannot be read", vs.read_record, store / "2.json")
    (store / "1.json").chmod(0o666)
    refused("untrusted", vs.read_record, store / "1.json")
    store.chmod(0o777)
    refused("untrusted", vs.trusted_dir, store)
    store.chmod(0o700)


def unit_process():
    result = vs.measured([SH, "-c", "exit 7"], 20)
    assert result["exit"] == 7 and not result["timeout"] and result["peak_rss_bytes"] > 100_000
    result = vs.measured([SH, "-c", "sleep 30 & wait"], 1)
    assert result["timeout"] and result["exit"] == -9 and result["elapsed_ms"] < 10_000


def unit_box(root):
    rows = vs.landed_rows(log((1, [], True), (2, [1], True), (3, [2], True)))
    context = hashlib.sha256(b"[1, 2, 3]").hexdigest()
    row = dict(schema=2, at=3, checked_at=3, **{"from": 1}, heads=[3], ok=True, exit=0, context=context, meaning_exact=True,
               statements_changed=[], spec_defs_changed=[], approved_changed=[], meaning_changed=[])
    path = root / "box.json"
    path.write_text(json.dumps([row]))
    vs.require_box_green(path, rows, 3)
    for base in (None, 3, 99):
        path.write_text(json.dumps([dict(row, **{"from": base})]))
        refused("box verdict", vs.require_box_green, path, rows, 3)
    path.write_text(json.dumps([row]))
    assert not vs.numbered_green(dict(row, stale=True))
    fork = vs.landed_rows(log((1, [], True), (2, [1], True), (3, [1], True)))
    refused("different history", vs.require_box_green, path, fork, 3)
    refused("--box-history", vs.require_box_green, None, rows, 3)
    refused("box verdict", vs.require_box_green, path, rows, 2)
    path.write_text(json.dumps([row, dict(row, ok=False, exit=1)]))
    refused("box verdict", vs.require_box_green, path, rows, 3)


def box_row(rows, n):
    # A synthetic worker verdict for selection tests on a linear fixture.
    return dict(schema=2, at=n, checked_at=n, heads=[n], ok=True, exit=0,
                context=vs.context(vs.ancestry(rows, n)), meaning_exact=True,
                statements_changed=[], spec_defs_changed=[], approved_changed=[],
                meaning_changed=[], **{"from": rows[n]["deps"][0]})


class Store:
    def __init__(self, root, mochi):
        self.root, self.mochi, self.evidence = root, mochi, root / "evidence"
        # Not PATH="/usr/bin:/bin": that is an FHS assumption, and where it does not hold
        # the fixture's own checks cannot be found. On this NixOS host /usr/bin holds
        # exactly one file (env) and /bin exactly one (sh), so `grep -q good tracked` died
        # with "grep: command not found" and exit 127 and this test could not run at all --
        # and because the scrubbed PATH is what the tool sees, it also blinded the tool's
        # discovery of where the utilities really are. Use the tool's OWN search path so
        # the two cannot drift: it still puts the FHS directories first, so on an FHS host
        # this is byte-for-byte the old value.
        self.env = dict(HOME=str(root), PATH=vs.default_search_path() + os.pathsep + str(Path(sys.executable).parent), MOCHI_CACHE=str(root / "cache"), MOCHI_DISK_FLOOR="0",
                        MOCHI_AUTO_UPGRADE="0", LEAN_NUM_THREADS="2", NO_PROXY="*")
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "tracked").write_text("good\n")
            self.env.update(genesis(mochi, mochi.with_name("mochid"), root, tmp))

        self.box = root / "box.json"
        self.box.write_text("[]")

    def run(self, args, code):
        result = subprocess.run([str(a) for a in args], cwd=self.root, env=self.env, capture_output=True,
                                text=True, timeout=120)
        assert result.returncode == code, (args, result)
        return result

    def cli(self, *args, code=0):
        return self.run([self.mochi, *args], code).stdout

    def tool(self, command, target, policy, *extra, code=0):
        return self.run([sys.executable, TOOL, command, target, "--policy", policy, "--evidence", self.evidence,
                         "--mochi", self.mochi, "--box-history", self.box, *extra], code)

    def rows(self):
        return vs.landed_rows(self.cli("log", "--json"))

    def edit(self, name, base, path, text):
        self.cli("workspace", "new", name, "--base", base)
        (self.root / "ws" / name / path).write_text(text)
        self.cli("land", "--intent", f"write {path}", name)
        rows = self.rows()
        n = max(rows)
        self.box.write_text(json.dumps(json.loads(self.box.read_text()) + [box_row(rows, n)]))
        return n

    def bytes(self):
        return [hashlib.sha256((self.root / ".mochi" / f).read_bytes()).hexdigest() for f in ("objects", "log")]

    def workspaces(self):
        return sorted(p.name for p in (self.root / "ws").iterdir()) if (self.root / "ws").exists() else []


def integration(root, mochi):
    s = Store(root, mochi)
    policy = write_policy(root / "policy.json", "grep -q good tracked", "test -f tracked")
    s.tool("check", 1, policy, code=4)
    first = s.edit("initial", "head", "tracked", "good first\n")
    before = s.bytes()
    record = json.loads(s.tool("check", first, policy).stdout)
    assert record["status"] == "passed" and len(record["checks"]) == 2
    assert all(c["peak_rss_bytes"] > 0 and c["elapsed_ms"] >= 0 for c in record["checks"])
    assert s.bytes() == before and s.workspaces() == ["initial"], "a check must land nothing and leave no workspace"

    # A red head: selection stays behind while --base head still moves.
    red = s.edit("breaks", "head", "tracked", "bad\n")
    s.tool("check", red, policy, code=1)
    before = s.bytes()
    chosen = json.loads(s.tool("select", "safe", policy).stdout)
    assert (chosen["selected"], chosen["heads"], chosen["behind"]) == (first, [red], 1), chosen
    assert [r["at"] for r in chosen["rejected"]] == [red]
    assert (root / "ws/safe/tracked").read_text() == "good first\n"
    assert (root / "ws/safe/.mochi/base").read_text().split() == [str(first)]
    assert s.bytes() == before, "selection must not publish"
    s.cli("workspace", "new", "ordinary", "--base", "head")
    assert (root / "ws/ordinary/.mochi/base").read_text().split() == [str(red)]

    # Never clobbers an existing workspace.
    (root / "ws/safe/mine").write_text("keep")
    s.tool("select", "safe", policy, code=4)
    assert (root / "ws/safe/mine").read_text() == "keep"

    # Another policy makes the evidence stale.
    stricter = write_policy(root / "stricter.json", "grep -q good tracked", "test -f tracked", "true")
    assert "stale" in s.tool("select", "none", stricter, code=4).stderr

    # A wrong state digest is caught against the real files, and cleaned up.
    path = s.evidence / f"{first}.json"
    saved = path.read_bytes()
    path.write_text(json.dumps(dict(json.loads(saved), state="0" * 64)))
    assert "are not the ones" in s.tool("select", "none", policy, code=4).stderr
    path.write_text(json.dumps(dict(json.loads(saved), history="0" * 64)))
    assert "different history" in s.tool("select", "none", policy, code=4).stderr
    path.write_bytes(saved)
    path.chmod(0o666)
    assert "untrusted" in s.tool("select", "none", policy, code=4).stderr
    path.chmod(0o600)
    assert "none" not in s.workspaces()

    # A check that rewrites its input leaves no pass behind.
    fixed = s.edit("fixes", "head", "tracked", "good again\n")
    cheat = write_policy(root / "cheat.json", "echo good > tracked")
    assert "modified tracked" in s.tool("check", fixed, cheat, code=4).stderr
    assert "did not complete" in s.tool("select", "none", cheat, code=4).stderr

    # A stale edit cannot manufacture another selectable revision.
    left = s.edit("left", fixed, "tracked", "good left\n")
    s.tool("check", left, policy)
    s.cli("workspace", "new", "stale", "--base", fixed)
    (root / "ws/stale/tracked").write_text("other\n")
    before = s.bytes()
    refused_edit = subprocess.run([mochi, "land", "--agent", "fixture", "--intent", "stale", "stale"],
                                  cwd=root, env=s.env, capture_output=True, timeout=120)
    assert refused_edit.returncode and s.bytes() == before
    assert (root / "ws/stale/tracked").read_text() == "other\n"
    chosen = json.loads(s.tool("select", "current", policy).stdout)
    assert (chosen["selected"], chosen["heads"], chosen["behind"]) == (left, [left], 0), chosen
    assert (root / "ws/current/tracked").read_text() == "good left\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--unit", action="store_true")
    parser.add_argument("--mochi", type=Path, default=TOOL.parent.parent / "spec/.lake/build/bin/mochi")
    opts = parser.parse_args()
    unit_history()
    unit_record()
    unit_process()
    for case in (unit_policy, unit_files, unit_box):
        with tempfile.TemporaryDirectory(prefix="validated-unit-") as temp:
            case(Path(temp).resolve())
    print("PASS: unit cases", flush=True)
    if opts.unit:
        return
    with tempfile.TemporaryDirectory(prefix="validated-store-") as temp:
        integration(Path(temp).resolve() / "store", opts.mochi.resolve(strict=True))
    print("PASS: real CLI cases")


if __name__ == "__main__":
    main()
