#!/bin/sh
# C15b on Mochi's own spec/: build-graph read sets from Lake's real import graph.
# A scratch store holds this workspace's spec/ sources. Agent x adds a line to
# a low module (Mochi/Impl/Hash.lean); agent y, on the same base, changes only
# Main.lean, which imports Hash only transitively and never names anything in
# it. With Lake's graph (tools/lake_imports.py) y's landing is stale on
# Hash.lean; without it, it is clean.
# Usage: tools/graph_reads_spec_test.sh (after `lake build mochi`; needs lake).
set -e
TOOLS=$(cd "$(dirname "$0")" && pwd); SPEC=$(cd "$TOOLS/../spec" && pwd)
M=$SPEC/.lake/build/bin/mochi
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
run() { set +e; out=$("$@" 2>/dev/null); rc=$?; set -e; }
code() { [ "$rc" = "$1" ] || fail "exit $rc, expected $1: $out"; }

mkdir -p src/spec
(cd "$SPEC" && find . -path ./.lake -prune -o \( -name '*.lean' -o -name lean-toolchain -o -name lake-manifest.json \) -print) |
  while read -r f; do mkdir -p "src/spec/$(dirname "$f")"; cp "$SPEC/$f" "src/spec/$f"; done
$M init >/dev/null; $M snapshot --agent setup src >/dev/null
for w in x y z; do run $M workspace new $w --base 1; code 0; done

# Lake's graph of y's workspace: Lake reads the package from y's own files
ln -s "$SPEC/.lake" ws/y/spec/.lake
python3 "$TOOLS/lake_imports.py" ws/y >/dev/null || fail "lake_imports"
n=$(wc -l < ws/y/.mochi/imports | tr -d ' ')
[ "$n" -gt 100 ] || fail "graph has $n modules"
rm ws/y/spec/.lake
grep -q "^spec/Main.lean	" ws/y/.mochi/imports || fail "no Main.lean in the graph"
grep -q "^spec/Mochi/Impl/Hash.lean	" ws/y/.mochi/imports || fail "no Hash.lean in the graph"

echo '-- C15b test' >> ws/x/spec/Mochi/Impl/Hash.lean
run $M land x --json; code 0; has "$out" '"flags":\["clean"\]'

echo '-- C15b test' >> ws/y/spec/Main.lean
run $M land y --json; code 3; has "$out" '"flags":\["stale"\]'
has "$out" '"workspace":"x","paths":\["spec/Mochi/Impl/Hash.lean"\]'
has "$out" '"decl_stale":\[\]'       # nothing Main.lean names changed: only the graph sees it
k=$(printf '%s' "$out" | python3 -c "import json,sys; print(len(json.load(sys.stdin)['build_reads']))")
echo "y: stale on Hash.lean through Lake's graph ($k files in the build-graph read set)"

# the same change without the graph is not stale
echo '-- C15b test' >> ws/z/spec/Main.lean
run $M land z --json
has "$out" '"stale":\[\]'; has "$out" '"build_reads":\[\]'
echo "graph reads on spec/: ok"
