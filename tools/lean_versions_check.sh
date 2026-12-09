#!/bin/sh
# C29: does Mochi's spec build, and do its checks pass, on each Lean toolchain?
#
#   tools/lean_versions_check.sh [TOOLCHAIN ...]
#
# Default toolchains: spec/lean-toolchain (the pin) and $MOCHI_LEAN_NEXT if set (the next
# release candidate, e.g. leanprover/lean4:v4.35.0). For each one, in a scratch copy of
# spec/ (copy-on-write where the file system can, so it costs no disk for sources) with
# lean-toolchain set to it: `lake build` of the default targets and of every lean_exe,
# then `impl_check`. A toolchain that is not installed is reported and skipped unless
# MOCHI_LEAN_INSTALL=1 (elan would download ~3 GB). Refuses to start below
# MOCHI_MIN_FREE_GB (default 20) free on the scratch file system.
#
# Prints one line per toolchain (ok / FAIL with the first errors) and a summary; exit 0
# only if every toolchain passed. Build logs stay in $MOCHI_LV_DIR (default a temp dir).
# The bump recipe that uses it is docs/lean-bump.md.
#
# MOCHI_LEAN_ROOT=DIR uses toolchain directories DIR/<name with / as -- and : as --->
# (the layout of elan's toolchains/ and the box's /opt/mochi-lean) instead of elan: each
# build runs with DIR/<name>/bin first on PATH. The box's nightly check
# (tools/site/mochid/mochi-lean-versions) runs it this way, as user mochi, without elan.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SPEC=$ROOT/spec
PIN=$(cat "$SPEC/lean-toolchain")
[ $# -gt 0 ] || set -- "$PIN" ${MOCHI_LEAN_NEXT:-}
OUT=${MOCHI_LV_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/mochi-lv.XXXXXX")}
mkdir -p "$OUT"
min=${MOCHI_MIN_FREE_GB:-20}
free=$(df -Pk "$OUT" | awk 'NR==2 {print int($4/1048576)}')
if [ "$free" -lt "$min" ]; then
  echo "lean_versions_check: only $free GB free on $OUT (need $min); not building" >&2; exit 2
fi
# copy-on-write copy of a tree: clonefile on APFS, reflink on btrfs/XFS, plain copy otherwise
cow() { cp -c -R "$1" "$2" 2>/dev/null || cp -R --reflink=auto "$1" "$2" 2>/dev/null || cp -R "$1" "$2"; }
tcdir() { printf %s "$1" | sed 's#/#--#; s#:#---#'; }
if [ -n "${MOCHI_LEAN_ROOT:-}" ]; then
  installed() { [ -x "$MOCHI_LEAN_ROOT/$(tcdir "$1")/bin/lake" ]; }
else
  installed() { elan toolchain list 2>/dev/null | sed 's/ .*//' | grep -qx "$1"; }
fi
# PATH for building with toolchain $1: its own bin first under MOCHI_LEAN_ROOT, else elan's
tcpath() { if [ -n "${MOCHI_LEAN_ROOT:-}" ]; then printf %s "$MOCHI_LEAN_ROOT/$(tcdir "$1")/bin:$PATH"; else printf %s "$PATH"; fi; }
exes=$(sed -n 's/^lean_exe[[:space:]]*«\{0,1\}\([^ »]*\)»\{0,1\}.*/\1/p' "$SPEC/lakefile.lean")
fails=0
for tc in "$@"; do
  slug=$(printf %s "$tc" | tr '/:' '__')
  if ! installed "$tc" && { [ -n "${MOCHI_LEAN_ROOT:-}" ] || [ "${MOCHI_LEAN_INSTALL:-0}" != 1 ]; }; then
    if [ -n "${MOCHI_LEAN_ROOT:-}" ]; then why="no $MOCHI_LEAN_ROOT/$(tcdir "$tc")"; else why="not installed; MOCHI_LEAN_INSTALL=1 to let elan fetch it"; fi
    echo "$tc: SKIP ($why)"; fails=$((fails+1)); continue
  fi
  W=$OUT/$slug
  rm -rf "$W"; mkdir -p "$W"
  # sources only: a build from another toolchain is never reused (its oleans would be rejected anyway)
  cow "$SPEC" "$W/spec"; rm -rf "$W/spec/.lake"
  printf '%s\n' "$tc" > "$W/spec/lean-toolchain"
  t0=$(date +%s)
  ok=1
  P=$(tcpath "$tc")
  ( cd "$W/spec" && PATH=$P lake build ) > "$W/build.log" 2>&1 || ok=0
  if [ $ok = 1 ]; then
    for e in $exes; do
      ( cd "$W/spec" && PATH=$P lake build "$e" ) >> "$W/build.log" 2>&1 || { ok=0; echo "exe $e failed" >> "$W/build.log"; }
    done
  fi
  if [ $ok = 1 ]; then
    ( cd "$W/spec" && ./.lake/build/bin/impl_check ) > "$W/impl_check.log" 2>&1 || { ok=0; echo "impl_check failed" >> "$W/build.log"; }
  fi
  # no sorry anywhere (Lean warns "declaration uses 'sorry'")
  if grep -q "declaration uses 'sorry'" "$W/build.log"; then ok=0; echo "sorry found" >> "$W/build.log"; fi
  secs=$(( $(date +%s) - t0 ))
  dep=$(grep -c "has been deprecated" "$W/build.log")
  if [ $ok = 1 ]; then
    echo "$tc: ok (${secs}s; $dep deprecation warnings; log $W/build.log)"
  else
    fails=$((fails+1))
    echo "$tc: FAIL (${secs}s; log $W/build.log)"
    grep -E "^error|failed|sorry found" "$W/build.log" | head -8 | sed 's/^/    /'
  fi
done
echo "lean_versions_check: $(( $# - fails ))/$# toolchains passed"
[ $fails = 0 ]
