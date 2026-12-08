#!/usr/bin/env python3
"""C15b: write Lake's import graph of a workspace to WS/.mochi/imports.

    tools/lake_imports.py WS            # e.g. ws/c15-graph
    mochi land --agent A --intent I WS  # land reads WS/.mochi/imports

For every Lake package in the workspace (a directory with a lakefile, outside
`.lake` and `.mochi`), every module (each `.lean` file but the lakefile) is
asked for its direct imports with `lake query +M:imports --json`, which is
the list Lake builds the module against. Each line written is

    <module's file> TAB <imported file> TAB ...

with workspace-relative `/` paths. Lake's `imports` facet lists only the
workspace's own modules: what a module gets from outside (Lean's own, `Std`,
`Lake`, a dependency's) is pinned by the package's `lake-manifest.json` and
`lean-toolchain`, so every module also imports those two files. Lake's
answer is trusted (docs/TCB.md, C15b); `mochi land` adds the import closure
of the Lean files a change writes to its read set (Agent/BuildGraph.lean).

Exit 0 and print a summary; exit 1 if Lake fails or answers a different
number of modules than asked.
"""
import json
import os
import subprocess
import sys

CHUNK = 150


def packages(ws):
    out = []
    for root, dirs, files in os.walk(ws):
        dirs[:] = [d for d in dirs if d not in (".lake", ".mochi", ".git")]
        if "lakefile.lean" in files or "lakefile.toml" in files:
            out.append(root)
    return sorted(out)


def modules(pkg):
    """Module name -> file path relative to the package."""
    mods = {}
    for root, dirs, files in os.walk(pkg):
        dirs[:] = [d for d in dirs if d not in (".lake", ".mochi", ".git")]
        # a nested package is its own
        if root != pkg and ("lakefile.lean" in files or "lakefile.toml" in files):
            dirs[:] = []
            continue
        for f in files:
            if f.endswith(".lean") and not (root == pkg and f == "lakefile.lean"):
                rel = os.path.relpath(os.path.join(root, f), pkg)
                mods[rel[: -len(".lean")].replace(os.sep, ".")] = rel
    return mods


def query(pkg, names):
    res = {}
    for i in range(0, len(names), CHUNK):
        chunk = names[i : i + CHUNK]
        p = subprocess.run(
            ["lake", "query", "--json"] + [f"+{m}:imports" for m in chunk],
            cwd=pkg, capture_output=True, text=True)
        lines = [l for l in p.stdout.splitlines() if l.strip()]
        if p.returncode != 0 or len(lines) != len(chunk):
            sys.stderr.write(f"lake query failed in {pkg} ({p.returncode}):\n{p.stderr}\n")
            sys.exit(1)
        for m, l in zip(chunk, lines):
            res[m] = json.loads(l)
    return res


def main():
    if len(sys.argv) != 2:
        sys.stderr.write(__doc__)
        sys.exit(2)
    ws = os.path.normpath(sys.argv[1])
    out = []
    nmods = nedges = 0
    for pkg in packages(ws):
        mods = modules(pkg)
        # a module Lake does not know (a stray .lean file) has no imports to report
        imps = query(pkg, sorted(mods))
        rel_pkg = os.path.relpath(pkg, ws)
        def wpath(rel):
            return "/".join(p for p in os.path.normpath(os.path.join(rel_pkg, rel)).split(os.sep) if p and p != ".")
        pins = [wpath(f) for f in ("lake-manifest.json", "lean-toolchain") if os.path.exists(os.path.join(pkg, f))]
        for m in sorted(mods):
            targets = []
            for im in imps[m]:
                ts = [wpath(mods[im])] if im in mods else pins
                for t in ts:
                    if t not in targets:
                        targets.append(t)
            targets += [t for t in pins if t not in targets]
            out.append("\t".join([wpath(mods[m])] + targets))
            nmods += 1
            nedges += len(targets)
    os.makedirs(os.path.join(ws, ".mochi"), exist_ok=True)
    dst = os.path.join(ws, ".mochi", "imports")
    with open(dst + ".tmp", "w") as f:
        f.write("".join(l + "\n" for l in out))
    os.replace(dst + ".tmp", dst)
    print(f"{dst}: {nmods} modules, {nedges} import edges")


if __name__ == "__main__":
    main()
