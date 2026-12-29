#!/usr/bin/env python3
"""Write a self-contained forge viewer page for one mochi repository.

One project is the single-project case of `tools/forge_site.py`: this script
runs the same queries (`site`, `histories`, `raws`) and writes one page.
Neither this script nor the page computes anything the forge answers; both
are untrusted clients (docs/forge-api.md).

It writes `blame/`, `hl/`, `outline/`, `change/`, `raw/` and `bundle.json`
next to the page, which the page fetches as needed, so open the site over
http, not file://.

Usage: tools/forge_view.py [REPO_DIR] [OUT.html]   (after `lake build mochi`)
MOCHI_BIN: the mochi binary. FORGE_BLAME=none writes no blame files (then
there is no file view and no line search).
FORGE_RAW=none writes no raw files. FORGE_CLONE: the clone URL shown under
the Code button.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import forge_site  # noqa: E402


def main():
    repo = sys.argv[1] if len(sys.argv) > 1 else "."
    dest = sys.argv[2] if len(sys.argv) > 2 else os.path.join(repo, "forge.html")
    name = os.path.basename(os.path.abspath(repo))
    keep_blame = os.environ.get("FORGE_BLAME") != "none"
    keep_raw = os.environ.get("FORGE_RAW") != "none"
    # a local store: flags by replay. The answer's diff lines are read inside the block, which
    # removes their temp file when it ends however it ends (forge_site.gather)
    with forge_site.gather(repo, name, -1, keep_blame, keep_raw, replay=True) as got:
        out_dir = os.path.dirname(os.path.abspath(dest))
        stats = forge_site.write_files(out_dir, got)
    site = {"title": "Mochi forge", "generated": forge_site.time.strftime(
        "%Y-%m-%d %H:%M UTC", forge_site.time.gmtime()), "root": "#/", "api": None,
        "clone": os.environ.get("FORGE_CLONE"),
        "blameBase": "blame/" if got["blame"] else None,
        "hlBase": "hl/" if stats["hl"] else None,
        "outlineBase": "outline/" if got["outline"] else None,
        "changeBase": "change/" if got["diffs"] else None,
        "readsBase": "reads/" if got["reads"] else None, "partBase": "part/",
        "rawBase": "raw/" if got["raw"] else None,
        "bundleUrl": "bundle.json" if stats["bundle"] else None,
        "bundleBytes": stats["bundle"]}
    size = forge_site.project_page(dest, name, stats["page"], site)
    cs = got["page"]["changes"]["changes"]
    print(f"wrote {dest}: {len(cs)} changes, {len(got['blame'])} blamed, "
          f"{len(got['outline'])} outlined, {len(got['raw'])} raw files, "
          f"page {size // 1024} kB, bundle {stats['bundle'] // 1024} kB")
    for n in got["notes"]:
        print(f"  note: {n}")


if __name__ == "__main__":
    main()
