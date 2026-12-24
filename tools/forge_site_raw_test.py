#!/usr/bin/env python3
"""`forge_site.raw_from_tree` gives a checkout's bytes, or nothing at all.

C31-R-forge-raws-memory. The site's raw files used to come from `mochi forge raws`,
which encodes every byte of every live file as its own list element and holds the whole
tree in one answer: measured on a clone of the live store, 39.9 MB across 4,412 files
peaks at 12,055 MB, against 64 MB and 645 ms to read the same bytes off a numbered
checkout. The `--daemon` route was supposed to avoid the local load and does not -- on
the box `forge:raws` is refused at the 120 s read cap, so every landing fell back to the
local path (12 min CPU, 14 G peak per rebuild).

Reading bytes off a checkout is only safe if it is ALL of them: a partial tree must send
the build back to `forge raws` rather than publish a file with no contents, or worse, the
wrong contents. So what is checked here is the refusal as much as the reading.

Usage: python3 tools/forge_site_raw_test.py
"""
import os
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import forge_site                                                    # noqa: E402

fails = []


def check(name, got, want):
    if got == want:
        print(f"  ok   {name}")
    else:
        print(f"  FAIL {name}: got {got!r} want {want!r}")
        fails.append(name)


def tree(root, files):
    for path, data in files.items():
        p = Path(root) / path
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)


with tempfile.TemporaryDirectory(prefix="forge-raw-") as t:
    # Text, something with a newline and a NUL, and bytes that are not valid UTF-8: the
    # answer is bytes, so nothing here may be decoded on the way through.
    files = {"README.md": b"# hi\n", "a/b.txt": b"one\ntwo\n",
             "bin/logo.png": bytes([0x89, 0x50, 0x4E, 0x47, 0x00, 0xFF, 0xFE]),
             "empty": b""}
    tree(t, files)
    live = sorted(files)

    got = forge_site.raw_from_tree(t, live)
    check("every live path is read", None if got is None else sorted(got), live)
    check("bytes are exact, including NUL and invalid UTF-8",
          None if got is None else {k: got[k] for k in files}, files)
    check("an empty file is kept, not dropped",
          None if got is None else got.get("empty"), b"")

    # A path the bundle names but the checkout does not have: fall back, do not guess.
    check("a missing path refuses the whole tree",
          forge_site.raw_from_tree(t, live + ["gone.txt"]), None)

    # A directory where a file is expected is not a file's bytes.
    os.mkdir(os.path.join(t, "adir"))
    check("a directory in place of a file refuses",
          forge_site.raw_from_tree(t, ["adir"]), None)

    # A symlink pointing out of the checkout is not this tree's content.
    outside = os.path.join(t, "..", "forge-raw-outside")
    Path(outside).write_bytes(b"not mine\n")
    try:
        os.symlink(outside, os.path.join(t, "escape"))
        check("a symlink out of the tree refuses",
              forge_site.raw_from_tree(t, ["escape"]), None)
    finally:
        os.unlink(outside)

    # No directory at all (the checkout failed): fall back rather than crash.
    check("a missing directory refuses",
          forge_site.raw_from_tree(os.path.join(t, "nope"), live), None)
    check("no directory given refuses", forge_site.raw_from_tree(None, live), None)

print("forge_site_raw_test: ok" if not fails else f"forge_site_raw_test: FAILED {fails}")
sys.exit(1 if fails else 0)
