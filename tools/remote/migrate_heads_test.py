#!/usr/bin/env python3
"""The migration gives any store one root: the head that holds every edit on main.

A landed change outside its history edits nothing and is superseded. It keeps its object
and number. Heads that each hold edits are refused, and nothing is staged."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json, os, subprocess, sys, tempfile
from pathlib import Path
TOOLS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(TOOLS))

ap = argparse.ArgumentParser()
for name in ("mochi", "mochid"):
    ap.add_argument("--" + name, required=True, type=lambda p: Path(p).resolve(strict=True))
a = ap.parse_args()
clean = {k: v for k, v in os.environ.items() if not k.startswith(("MOCHI_", "MOCHID_"))}
clean.update(MOCHI_AUTO_UPGRADE="0", MOCHI_CAS="0")
E2, E3 = "edit:1:a:two", "edit:2:a:three"
# steps after change 1 -> (root, superseded, a.txt), or None when no head holds every edit
SHAPES = {
    "one head": ([E2, E3], (3, [], "three")),
    "a new idle head on an old change": ([E2, E3, "idle:1"], (3, [4], "three")),
    "an edit landed beside an idle head": ([E2, "idle:1", E3], (4, [3], "three")),
    "idle changes in a row": ([E2, E3, "idle:1", "idle:4"], (3, [4, 5], "three")),
    "three heads": ([E2, "idle:1", E3, "idle:2"], (4, [3, 5], "three")),
    "an idle change on the root": ([E2, "idle:2"], (3, [], "two")),
    "only idle heads": (["idle:1", "idle:1"], (3, [2], "a")),
    "edits on both heads": ([E2, "edit:1:b:other"], None),
    "a mode on the other head": ([E2, "exe:1:b"], None),
    "an edit under an idle head": ([E2, "edit:1:b:other", "idle:3"], None),
    "one file edited on both heads": ([E2, "edit:1:a:other"], None),
}


def files(d):
    return {f: (d / ".mochi" / f).read_bytes() for f in ("objects", "log")}


def case(tmp, item):
    name, (steps, want) = item
    d = tmp / name.replace(" ", "-")
    old, stage, client = d / "old", d / "stage", d / "client"
    client.mkdir(parents=True)
    subprocess.run(["lake", "env", "lean", "--run", TOOLS / "fuzz/HeadsGenesis.lean", old, *steps],
                   cwd=TOOLS.parent / "spec", check=True)
    before = files(old)
    checker = TOOLS / "publication_check.py"
    r = subprocess.run([sys.executable, "-B", TOOLS / "migrate_publication.py", old, stage, "--checker", checker],
                       env=clean, capture_output=True, text=True)
    assert files(old) == before, name
    if want is None:
        assert r.returncode and ("before migrating" in r.stderr) and not stage.exists(), (name, r.stderr)
        return name
    assert r.returncode == 0, (name, r.stderr)
    root, gone, text = want
    record = json.loads((stage / "trusted.json").read_text())
    assert (record["head"], record["superseded"]) == (root, gone), (name, record)
    assert files(stage / "archive") == before, name
    now = files(stage / "active")
    assert now["objects"].endswith(before["objects"]), name
    assert (now["log"] == before["log"]) == (gone == []), name
    env = dict(clean, MOCHI_CHECKER_ROOT=str(TOOLS.parent), MOCHI_PUBLICATION_CHECKER=str(checker),
               MOCHI_PUBLICATION_SEED=str(stage / "seed"), MOCHI_STATEMENTS_DIR=str(stage / "checks"),
               MOCHI_PROPOSALS=str(d / "private"), MOCHI_PUBLICATION_TIMEOUT_MS="120000")
    from fuzz.checked_genesis import serving
    with serving(a.mochid, stage / "active", env) as url:
        def run(*args):
            r = subprocess.run([a.mochi, *args, "--remote", url], cwd=client, env=env, capture_output=True, text=True, timeout=60)
            assert r.returncode == 0, (name, args, r.stdout, r.stderr)
            return r.stdout
        def rows():
            return {c["id"]: c for c in json.loads(run("log", "--json"))["changes"]}
        first = rows()
        last = len(steps) + 1
        assert sorted(first) == list(range(1, last + 1)), (name, sorted(first))
        assert [i for i in sorted(first) if not first[i]["landed"]] == gone, name
        run("workspace", "new", "w", "--base", "head")
        w = client / "ws/w"
        assert (w / ".mochi/base").read_text().strip() == str(root) and (w / "a.txt").read_text() == text + "\n", name
        (w / "b.txt").write_text("after\n")
        run("land", "--agent", "t", "--intent", "after", "w")
        after = rows()
        # A superseded number is never given to another change.
        assert after[last + 1]["landed"] and after[last + 1]["deps"] == [root], (name, after[last + 1])
        assert [i for i in sorted(after) if not after[i]["landed"]] == gone, name
    return name


with tempfile.TemporaryDirectory(prefix="migrate-heads-") as tmp, ThreadPoolExecutor(4) as pool:
    for name in pool.map(lambda item: case(Path(tmp), item), SHAPES.items()):
        print("ok:", name, flush=True)
