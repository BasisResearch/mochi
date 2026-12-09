#!/bin/sh
# C29: build `leanfacts` with a given Lean toolchain, for the statement check of projects
# on that toolchain (docs/multi-lean.md).
#
#   tools/leanfacts_for.sh TOOLCHAIN [DIR]
#
# Builds spec/'s `leanfacts` in a copy-on-write scratch copy of spec/ whose lean-toolchain
# is TOOLCHAIN, and installs it as DIR/<lean --githash>/leanfacts (DIR default
# ~/.cache/mochi/leanfacts). Point MOCHI_LEANFACTS at DIR and `mochi land` runs the build
# for each workspace's own Lean (`mochi toolchain leanfacts WS` shows which). Needs the
# toolchain installed (it never downloads one) and Mochi's spec to build on it
# (tools/lean_versions_check.sh TOOLCHAIN says whether it does).
set -eu
[ $# -ge 1 ] || { echo "usage: $0 TOOLCHAIN [DIR]" >&2; exit 2; }
tc=$1
DIR=${2:-$HOME/.cache/mochi/leanfacts}
ROOT=$(cd "$(dirname "$0")/.." && pwd)
elan toolchain list 2>/dev/null | sed 's/ .*//' | grep -qx "$tc" || { echo "$tc is not installed (elan toolchain install $tc)" >&2; exit 1; }
W=$(mktemp -d "${TMPDIR:-/tmp}/leanfacts-for.XXXXXX"); trap 'rm -rf "$W"' EXIT
cp -c -R "$ROOT/spec" "$W/spec" 2>/dev/null || cp -R --reflink=auto "$ROOT/spec" "$W/spec" 2>/dev/null || cp -R "$ROOT/spec" "$W/spec"
rm -rf "$W/spec/.lake"
printf '%s\n' "$tc" > "$W/spec/lean-toolchain"
(cd "$W/spec" && lake build leanfacts >"$W/build.log" 2>&1) || { tail -20 "$W/build.log" >&2; exit 1; }
h=$(cd "$W/spec" && lean --githash)
mkdir -p "$DIR/$h"
cp "$W/spec/.lake/build/bin/leanfacts" "$DIR/$h/leanfacts.tmp" && mv "$DIR/$h/leanfacts.tmp" "$DIR/$h/leanfacts"
printf '%s\n' "$tc" > "$DIR/$h/toolchain"
echo "leanfacts for $tc ($h): $DIR/$h/leanfacts"
