#!/bin/sh
# Mandatory pre-landing gate. Rebuild, then run every regression serially on
# private stores. A known failure must still reproduce its bug; XPASS is red.
set -eu
LC_ALL=C; export LC_ALL
RG_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
RG_ROOT=$(CDPATH= cd -- "$RG_DIR/../../.." && pwd)
RG_WORK=$(mktemp -d)
trap 'rm -rf "$RG_WORK"' 0
trap 'exit 130' INT
trap 'exit 143' TERM
if [ "$#" != 0 ]; then
  echo 'usage: tools/fuzz/regress/run_all.sh (builds spec/.lake/build/bin/mochi and mochid)' >&2
  exit 2
fi

# Validate the allowlist before building. Missing/renamed scripts and duplicate
# rows must not silently turn a known regression into a skipped one.
if ! awk '
  /^[[:space:]]*#/ || NF == 0 { next }
  NF != 2 || $1 !~ /^[A-Za-z0-9_][A-Za-z0-9_.-]*[.]sh$/ ||
    $2 !~ /^[A-Za-z0-9_][A-Za-z0-9_.-]*$/ || $1 == "run_all.sh" || seen[$1]++ {
      print "invalid/duplicate known-failing entry at line " NR > "/dev/stderr"; bad=1; next
    }
  { print $1, $2 }
  END { exit bad }
' "$RG_DIR/known-failing.tsv" >"$RG_WORK/known"; then
  exit 1
fi
while read -r RG_NAME RG_BUG; do
  if [ ! -f "$RG_DIR/$RG_NAME" ] || [ ! -f "$RG_ROOT/coord/tasks/$RG_BUG.json" ]; then
    echo "FAIL: stale known-failing entry: $RG_NAME ($RG_BUG); script or bug item missing" >&2
    exit 1
  fi
done <"$RG_WORK/known"

echo 'fuzz regressions: building current mochi and mochid (6 Lean threads)'
if ! (cd "$RG_ROOT/spec" && env LEAN_NUM_THREADS=6 nice lake build mochi mochid) >"$RG_WORK/build.log" 2>&1; then
  cat "$RG_WORK/build.log" >&2
  echo 'FAIL: regression binaries did not build; no regressions were run' >&2
  exit 1
fi
RG_M=$RG_ROOT/spec/.lake/build/bin/mochi
RG_D=$RG_ROOT/spec/.lake/build/bin/mochid
if [ ! -x "$RG_M" ] || [ ! -x "$RG_D" ]; then
  echo 'FAIL: build did not produce executable mochi and mochid' >&2
  exit 1
fi

RG_PASS=0; RG_EXPECTED=0; RG_FAIL=0; RG_TOTAL=0
for RG_SCRIPT in "$RG_DIR"/*.sh; do
  [ -f "$RG_SCRIPT" ] || continue
  RG_NAME=${RG_SCRIPT##*/}
  [ "$RG_NAME" != run_all.sh ] || continue
  RG_TOTAL=$((RG_TOTAL + 1))
  RG_BUG=$(awk -v script="$RG_NAME" '$1 == script { print $2 }' "$RG_WORK/known")
  RG_CODE=0
  # Never inherit a production remote, token or automatic upgrade into fixtures.
  (unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
   sh "$RG_SCRIPT" "$RG_M" "$RG_D") >"$RG_WORK/case.log" 2>&1 || RG_CODE=$?
  if [ -n "$RG_BUG" ]; then
    if [ "$RG_CODE" = 1 ] && grep -q '^REPRODUCED:' "$RG_WORK/case.log"; then
      echo "still failing as expected: $RG_NAME ($RG_BUG)"
      RG_EXPECTED=$((RG_EXPECTED + 1))
      continue
    fi
    if [ "$RG_CODE" = 0 ]; then
      echo "FAIL: known regression now PASSES: $RG_NAME ($RG_BUG); remove its known-failing entry" >&2
    else
      echo "FAIL: known regression did not reproduce its bug: $RG_NAME ($RG_BUG), exit $RG_CODE" >&2
    fi
  elif [ "$RG_CODE" = 0 ]; then
    echo "PASS: $RG_NAME"
    RG_PASS=$((RG_PASS + 1))
    continue
  else
    echo "FAIL: unexpected regression failure: $RG_NAME, exit $RG_CODE" >&2
  fi
  cat "$RG_WORK/case.log" >&2
  RG_FAIL=$((RG_FAIL + 1))
done
if [ "$RG_TOTAL" = 0 ]; then
  echo 'FAIL: no regression scripts found' >&2
  exit 1
fi
echo "fuzz regressions: $RG_PASS passed, $RG_EXPECTED still failing as expected, $RG_FAIL failed"
[ "$RG_FAIL" = 0 ]
