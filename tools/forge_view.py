#!/usr/bin/env python3
"""Write a self-contained forge viewer page for a mochi repository.

Runs `mochi forge changes`, `files`, `conflicts` and `blame PATH` for every
live file (each answer is the proved one: docs/forge-api.md), bundles the
JSON answers, and embeds them in a copy of viewer/forge.html. Neither this
script nor the page computes anything the forge answers; both are untrusted
clients.

Usage: tools/forge_view.py [REPO_DIR] [OUT.html]   (after `lake build mochi`)
"""
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
MOCHI = os.environ.get("MOCHI_BIN") or os.path.join(HERE, "..", "spec", ".lake", "build", "bin", "mochi")
VIEWER = os.path.join(HERE, "..", "viewer", "forge.html")
PLACEHOLDER = '<script id="forge-data" type="application/json">null</script>'


def forge(repo, *q):
    out = subprocess.run([MOCHI, "forge", *q], cwd=repo, capture_output=True, text=True)
    if out.returncode != 0:
        sys.exit(f"mochi forge {' '.join(q)}: {out.stderr.strip()}")
    return json.loads(out.stdout)


def main():
    repo = sys.argv[1] if len(sys.argv) > 1 else "."
    dest = sys.argv[2] if len(sys.argv) > 2 else os.path.join(repo, "forge.html")
    bundle = {q: forge(repo, q) for q in ("changes", "files", "conflicts")}
    paths = ["/".join(f["path"]) for f in (bundle["files"]["files"] or [])]
    # FORGE_BLAME: comma-separated paths to blame, or "none"; default every file.
    # Each `mochi forge blame` reloads the store, so large repos want a short list.
    want = os.environ.get("FORGE_BLAME")
    if want is not None:
        keep = set() if want == "none" else set(want.split(","))
        paths = [p for p in paths if p in keep]
    bundle["blame"] = {p: forge(repo, "blame", p) for p in paths}
    page = open(VIEWER, encoding="utf-8").read()
    assert PLACEHOLDER in page
    # `</` cannot end the script element early once escaped; JSON.parse reads `<\/` as `</`.
    payload = json.dumps(bundle, ensure_ascii=False).replace("</", "<\\/")
    page = page.replace(PLACEHOLDER, f'<script id="forge-data" type="application/json">{payload}</script>')
    with open(dest, "w", encoding="utf-8") as f:
        f.write(page)
    print(f"wrote {dest}: {len(bundle['changes']['changes'])} changes, {len(paths)} files")


if __name__ == "__main__":
    main()
