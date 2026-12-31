#!/bin/sh
# C31-R-forge-raws-memory: a SYMLINKED live file must be served from the checkout.
#
# `forge_site.py`'s `raw_from_tree` reads every live file's bytes off a checkout so the
# build never runs `mochi forge raws`, which loads the store: measured on kensa at change
# 658, 19,928 MB peak for 183.9 MB of content, against a 16 G unit cap -- the OOM kills of
# mochi-host-forge@kensa on 2026-12-26.
#
# It read every path with `isfile` + `open`, which FOLLOW a symlink. A link is recorded as
# its own target (C27-R-modes-land: `readlink`, git's 120000 blob, `.mochi/modes`), so
# following it read the wrong bytes -- and a link that dangles or leaves the tree is not a
# file at all, so the whole tree was refused and every build fell onto the 20 GB fallback.
# Kensa has 37 links, 20 of them dangling, so its checkout route never once held.
#
# This fixture passes when a tree with a plain file, an in-tree link, a dangling link and a
# link out of the tree is served ENTIRELY from the checkout, with every byte equal to what
# `mochi forge raws` answers.
# Usage: tools/fuzz/regress/forge_raws_symlink.sh [MOCHI]
set -u
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi}
[ -x "$M" ] || { echo "skip: no mochi (lake build mochi)"; exit 0; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
cd "$T" || exit 1
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p src/d
printf 'hello\n' > src/a.txt
printf 'deep\n' > src/d/b.txt
ln -s a.txt src/link.txt              # resolves inside the tree
ln -s nowhere.txt src/dangling.txt    # dangles: `isfile` is false
ln -s ../../outside.txt src/d/out.txt # leaves the tree: `realpath` escapes it
mkdir m && cd m || exit 1
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$R/spec/.lake/build/bin/mochid" \
  --store "." --source "$T/src" --env "$T/0.env" >/dev/null || exit 1
. "$T/0.env"
$M workspace new w --base head >/dev/null 2>&1 || fail "workspace new"
$M forge raws > "$T/raws.json" 2>/dev/null || fail "forge raws"

MOCHI_RAWS_JSON=$T/raws.json MOCHI_TREE=$T/m/ws/w REPO_ROOT=$R python3 -B - <<'PY'
import json, os, sys
sys.path.insert(0, os.path.join(os.environ["REPO_ROOT"], "tools"))
import forge_site

tree = os.environ["MOCHI_TREE"]
raws = json.load(open(os.environ["MOCHI_RAWS_JSON"]))["raws"]
want = {forge_site.path_str(r["path"]): bytes(r["raw"]) for r in raws if r["raw"] is not None}
bad = []
if not want:
    bad.append("`forge raws` answered no bytes at all; the fixture's store is wrong")
for p in ("a.txt", "link.txt", "dangling.txt", "d/out.txt"):
    if p not in want:
        bad.append(f"`forge raws` has no bytes for {p}")

got = forge_site.raw_from_tree(tree, list(want))
if got is None:
    bad.append("raw_from_tree refused the whole tree; the build would fall back to "
               "`forge raws` and load the store")
else:
    for p, b in sorted(want.items()):
        if p not in got:
            bad.append(f"{p}: no bytes from the checkout")
        elif got[p] != b:
            bad.append(f"{p}: checkout gave {got[p]!r}, `forge raws` says {b!r}")
    # a link's bytes are its target, not the target's content
    if got.get("link.txt") == b"hello\n":
        bad.append("link.txt was read THROUGH the link: that is the target file's content, "
                   "not the link's own bytes")

# the all-or-nothing guard still holds: a live path the tree does not have is a hole, and a
# hole must send the caller to `forge raws` rather than publish a partial tree
if forge_site.raw_from_tree(tree, list(want) + ["not/here.txt"]) is not None:
    bad.append("a missing live path was accepted; an incomplete tree must return None")
if forge_site.raw_from_tree(tree, ["../escape.txt"]) is not None:
    bad.append("a path escaping the tree was accepted")

for m in bad:
    print("  " + m)
print("REPRODUCED: the checkout route does not serve symlinked files" if bad
      else f"ok: {len(got)} files, links included, served from the checkout and equal to `forge raws`")
raise SystemExit(1 if bad else 0)
PY
