#!/bin/sh
# Transition helper (C18): land a git revision's tree on the canonical store through
# mochid, as one change on the head, until agents land in Mochi directly.
# Usage: tools/site/mochid/sync-from-git.sh [REV] [URL]   (needs the token: MOCHI_TOKEN or ~/.config/mochi/token)
set -e
REV=${1:-main}; URL=${2:-https://mochi.kirancodes.me}
R=$(cd "$(dirname "$0")/../../.." && pwd); M=${MOCHI_BIN:-$R/spec/.lake/build/bin/mochi}
sha=$(git -C "$R" rev-parse --short "$REV")
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
# A numbered base, not `head`: `--base head` lands a merge when main has several heads, and
# on a pinned tree that merge is refused for want of a joined-tree statement check. Nothing
# here needs a merge -- it lands one change on top of whatever main's newest is.
at=$($M log -n 1 --remote "$URL" | awk 'NR==1{print $1}')
case "$at" in '' | *[!0-9]*) echo "sync-from-git: could not read main's newest change" >&2; exit 1 ;; esac
$M workspace new sync --base "$at" --remote "$URL" >/dev/null
find ws/sync -mindepth 1 -maxdepth 1 ! -name .mochi -exec rm -rf {} +
git -C "$R" archive "$REV" | tar -x -C ws/sync
$M land --agent git-sync --intent "sync from git $REV $sha" sync --remote "$URL"
