#!/bin/bash
# Kiran's rule for C27 (and for every change to spec/): no existing theorem statement or spec
# definition of spec/Mochi changes, weakens or is deleted unless NEW adds an approval of it to
# spec/pinned (a line OLD already has approved an earlier change).
# Compares two built trees of spec/ with `leanfacts tree-nodes` and `tree-check`: every module under
# Mochi/ is built in both (Lake reuses what is current), then the written theorems of OLD and the
# written definitions of OLD's Mochi/Spec are checked in NEW. Prints tree-check's JSON; exit 0
# clean, 3 something changed, 4 it could not compare.
# Usage: tools/spec_statements.sh OLD_SPEC NEW_SPEC [LEANFACTS]
#   e.g. tools/spec_statements.sh ../main/spec spec   (a workspace of main's head, and yours)
# The server makes the same check before it publishes a landing (tools/publication_check.py).
set -euo pipefail
TOOLS=$(cd "$(dirname "$0")" && pwd); OLD=$(cd "$1" && pwd); NEW=$(cd "$2" && pwd)
LF=${3:-$NEW/.lake/build/bin/leanfacts}
[ -x "$LF" ] || { echo "no leanfacts at $LF (lake build leanfacts)" >&2; exit 4; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
for d in "$OLD" "$NEW"; do
  mods=$(cd "$d" && { echo Mochi; find Mochi -name '*.lean' | sed 's/\.lean$//; s#/#.#g'; } | sort -u)
  # shellcheck disable=SC2086
  (cd "$d" && LEAN_NUM_THREADS=${MOCHI_LEAN_THREADS:-4} lake build $mods >"$T/build.log" 2>&1) || { tail -20 "$T/build.log" >&2; echo "build failed in $d" >&2; exit 4; }
done
"$LF" tree-nodes "$OLD" Mochi "$T/old.nodes" >&2
"$LF" tree-nodes "$NEW" Mochi "$T/new.nodes" >&2
python3 -B "$TOOLS/publication_check.py" --approvals "$OLD/pinned" "$NEW/pinned" > "$T/approvals"
set +e
"$LF" tree-check "$T/old.nodes" "$T/new.nodes" "$T/approvals"
