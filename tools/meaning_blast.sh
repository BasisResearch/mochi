#!/bin/sh
# How many pinned theorem meanings does a change move? The cheap version of
# tools/spec_statements.sh: the OLD tree's nodes are generated once and cached,
# so a probe only rebuilds the tree you edited.
#
#   tools/meaning_blast.sh OLD_SPEC NEW_SPEC [CACHE]
#
# Prints tree-check's JSON. Use it BEFORE writing a tower, to pick a flip point
# whose meaning_changed is empty, rather than after (claude-speed1, 2026-12-28:
# a correct, proved, suite-green in-place narrow moved 725 theorem meanings and
# POLICY-A cannot certify a theorem, only a definition).
set -eu
OLD=$(cd "$1" && pwd); NEW=$(cd "$2" && pwd)
CACHE=${3:-${TMPDIR:-/tmp}/mochi-meaning-blast-cache}
LF=$NEW/.lake/build/bin/leanfacts
[ -x "$LF" ] || { echo "no leanfacts at $LF (cd $NEW && lake build leanfacts)" >&2; exit 4; }
mkdir -p "$CACHE"
mods() { (cd "$1" && { echo Mochi; find Mochi -name '*.lean' | sed 's/\.lean$//; s#/#.#g'; } | sort -u); }

key=$(echo "$OLD" | tr / _)
if [ ! -s "$CACHE/$key.nodes.decls" ]; then
  echo "building OLD $OLD (once)" >&2
  # shellcheck disable=SC2046
  (cd "$OLD" && LEAN_NUM_THREADS=${MOCHI_LEAN_THREADS:-4} lake build $(mods "$OLD") >/dev/null 2>&1) \
    || { echo "build failed in $OLD" >&2; exit 4; }
  "$LF" tree-nodes "$OLD" Mochi "$CACHE/$key.nodes" >&2
fi

# shellcheck disable=SC2046
(cd "$NEW" && LEAN_NUM_THREADS=${MOCHI_LEAN_THREADS:-4} lake build $(mods "$NEW") >/dev/null 2>&1) \
  || { echo "build failed in $NEW" >&2; exit 4; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
"$LF" tree-nodes "$NEW" Mochi "$T/new.nodes" >&2
set +e
"$LF" tree-check "$CACHE/$key.nodes" "$T/new.nodes" "$NEW/pinned"
rc=$?
set -e
exit $rc
