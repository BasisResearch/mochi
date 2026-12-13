#!/usr/bin/env python3
"""Reproduce duplicate resolve placements in isolated local Mochi stores."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess


def exercise(root, mochi, mode):
    root.mkdir()
    source = root / "src"
    source.mkdir()
    (source / "shared.txt").write_text("old\n")
    store = root / "store"
    store.mkdir()
    env = os.environ.copy()
    env.pop("MOCHI_REMOTE", None)
    env["MOCHI_TYPED_RESOLVE"] = "0"
    commands = []

    def run(*args):
        p = subprocess.run(
            [mochi, *args], cwd=store, env=env, text=True,
            capture_output=True, timeout=60,
        )
        commands.append({"args": args, "exit": p.returncode,
                         "stdout": p.stdout, "stderr": p.stderr})
        (root / "commands.json").write_text(json.dumps(commands, indent=2) + "\n")
        return p

    assert run("init").returncode == 0
    assert run("snapshot", "--agent", "setup", str(source)).returncode == 0
    for ws in ("old", "other"):
        assert run("workspace", "new", ws, "--base", "head").returncode == 0
    old, other = (store / "ws" / ws for ws in ("old", "other"))
    (other / "shared.txt").write_text("new\n")
    for i in range(15):
        (other / f"added-{i:02}.txt").write_text(f"from other {i}\n")
    assert run("land", "--intent", "concurrent current files", "other").returncode in (0, 3)
    (old / "own.txt").write_text("own\n")
    (old / ".mochi/reads").write_text("shared.txt\n")
    assert run("land", "--intent", "stale own branch", "old").returncode == 3
    assert run("workspace", "new", "headcopy", "--base", "head").returncode == 0
    if mode == "copy_into_old":
        for f in (store / "ws/headcopy").iterdir():
            if f.name != ".mochi" and f.is_file():
                shutil.copyfile(f, old / f.name)
    resolver = "headcopy" if mode == "fresh_head" else "old"
    base = (store / "ws" / resolver / ".mochi/base").read_text()
    status = run("workspace", "status", resolver)
    c = run("conflicts", "--json")
    data = json.loads(c.stdout)
    items = data if isinstance(data, list) else data["items"]
    ids = [i["id"] for i in items if i.get("workspace") == "old" and i.get("open")]
    assert len(ids) == 1, ids
    result = run("resolve", *ids, "--workspace", resolver, "--json",
                 "--intent", "resolve without further file edits")
    reply = json.loads(result.stdout)
    show = run("show")
    broken = "CONFLICT in the tree" in show.stdout
    expected_broken = mode == "copy_into_old"
    assert broken == expected_broken, (mode, reply, show.stdout)
    assert len(reply.get("tree_conflicts", [])) == (30 if expected_broken else 0)
    if mode == "fresh_head":
        assert result.returncode == 0 and reply["resolved"] == ids
    evidence = {
        "mode": mode, "base_before_resolve": base.strip(),
        "status_before_resolve": status.stdout, "ids": ids,
        "resolve_exit": result.returncode, "reply": reply,
        "tree_broken": broken, "show": show.stdout,
    }
    (root / "result.json").write_text(json.dumps(evidence, indent=2) + "\n")
    return {"mode": mode, "base": base.strip(), "exit": result.returncode,
            "tree_conflicts": len(reply.get("tree_conflicts", [])), "broken": broken}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path, help="new output directory; never a live store")
    p.add_argument("--mochi", default=shutil.which("mochi"))
    args = p.parse_args()
    if not args.mochi:
        p.error("mochi executable required")
    root = args.out.resolve()
    root.mkdir(exist_ok=False)
    results = [exercise(root / mode, args.mochi, mode) for mode in
               ("copy_into_old", "unchanged_old", "fresh_head")]
    (root / "summary.json").write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))
    print("mismatches 0")


if __name__ == "__main__":
    main()
