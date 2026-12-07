#!/usr/bin/env python3
"""Write a self-contained forge viewer page for one mochi repository.

One project is the single-project case of `tools/forge_site.py`: this script
runs the same queries (`bundle`, `histories`, the proof-marker `search`es and
`change` per change when there are few) and writes one page. Neither this
script nor the page computes anything the forge answers; both are untrusted
clients (docs/forge-api.md).

It writes `blame/<path>.json`, `change/<id>.json`, `raw/<path>` and
`bundle.json` next to the page, which the page fetches as needed, so open the
site over http, not file://.

Usage: tools/forge_view.py [REPO_DIR] [OUT.html]   (after `lake build mochi`)
MOCHI_BIN: the mochi binary. FORGE_BLAME=none writes no blame files (then
there is no file view and no line search). FORGE_MARKERS: proof markers for
the Proofs tab, comma-separated ("" to skip). FORGE_RAW=none writes no raw
files. FORGE_CLONE: the clone URL shown under the Code button.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import forge_site  # noqa: E402


def main():
    repo = sys.argv[1] if len(sys.argv) > 1 else "."
    dest = sys.argv[2] if len(sys.argv) > 2 else os.path.join(repo, "forge.html")
    name = os.path.basename(os.path.abspath(repo))
    markers = os.environ.get("FORGE_MARKERS")
    markers = ["sorry", "native_decide"] if markers is None else [m for m in markers.split(",") if m]
    keep_blame = os.environ.get("FORGE_BLAME") != "none"
    keep_raw = os.environ.get("FORGE_RAW") != "none"
    block, notes, _, bundle, blame, per_change, raw = forge_site.gather(
        repo, name, markers, 40, keep_blame, keep_raw)
    out_dir = os.path.dirname(os.path.abspath(dest))
    bundle_bytes, raw_bytes = forge_site.write_lazy(out_dir, bundle, blame, per_change, raw)
    site = {"title": "Mochi forge", "generated": forge_site.time.strftime(
        "%Y-%m-%d %H:%M UTC", forge_site.time.gmtime()), "root": "#/", "api": None,
        "clone": os.environ.get("FORGE_CLONE"), "blameBase": "blame/" if blame else None,
        "changeBase": "change/" if per_change else None,
        "rawBase": "raw/" if raw else None,
        "bundleUrl": "bundle.json" if bundle_bytes else None, "bundleBytes": bundle_bytes}
    size = forge_site.project_page(dest, name, block, site)
    cs = block["changes"]["changes"]
    print(f"wrote {dest}: {len(cs)} changes, {len(blame)} blame files, {len(per_change)} change "
          f"files, {len(raw)} raw files, page {size // 1024} kB, "
          f"bundle {bundle_bytes // 1024} kB")
    for n in notes:
        print(f"  note: {n}")


if __name__ == "__main__":
    main()
