#!/bin/sh
# End-to-end check of `mochi build-cache` (C15a; docs/build-cache.md) on a small Lake
# package: put, get into a fresh copy (Lake then rebuilds nothing), an edited module
# invalidates exactly itself and its importers, a corrupt blob is never written, and a
# hostile index line is ignored.
# Usage: tools/build_cache_test.sh (after `lake build mochi`; needs lake on PATH).
set -e
M=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin/mochi
TC=$(cat "$(dirname "$0")/../spec/lean-toolchain")
T=$(mktemp -d); trap 'chmod -R u+w "$T"; rm -rf "$T"' EXIT; cd "$T"
export MOCHI_CACHE="$T/machine-cache"   # never the real per-machine cache (docs/disk.md)
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }

mkdir -p a/P
echo "$TC" > a/lean-toolchain
cat > a/lakefile.lean <<'EOF'
import Lake
open Lake DSL
package p
@[default_target] lean_lib P where roots := #[`P.A, `P.B, `P.C]
EOF
echo 'def a : Nat := 1' > a/P/A.lean
printf 'import P.A\ndef b : Nat := a + 1\n' > a/P/B.lean
echo 'def c : Nat := 3' > a/P/C.lean
(cd a && lake build >/dev/null 2>&1) || fail "build"

out=$(cd a && "$M" build-cache put --dir "$T/cache"); has "$out" "3 new records"
out=$(cd a && "$M" build-cache put --dir "$T/cache"); has "$out" "0 new records"

# a fresh copy: every entry valid, Lake rebuilds nothing
mkdir b; cp -R a/P a/lean-toolchain a/lakefile.lean a/lake-manifest.json b/
out=$(cd b && "$M" build-cache get --dir "$T/cache"); has "$out" "3 valid"; has "$out" "0 missing"
out=$(cd b && lake build 2>&1); printf '%s\n' "$out" | grep -q "Built P\." && fail "rebuilt after get: $out"

# again: everything already present
out=$(cd b && "$M" build-cache get --dir "$T/cache"); has "$out" "0 placed"

# edit A: A and B (imports A) are invalid, C is still used
mkdir c; cp -R a/P a/lean-toolchain a/lakefile.lean a/lake-manifest.json c/
echo 'def a : Nat := 2' > c/P/A.lean
out=$(cd c && "$M" build-cache get --dir "$T/cache"); has "$out" "1 valid"
[ -f c/.lake/build/lib/lean/P/C.olean ] || fail "C not filled"
[ -f c/.lake/build/lib/lean/P/A.olean ] && fail "A filled after edit"
[ -f c/.lake/build/lib/lean/P/B.olean ] && fail "B filled though its import changed"
out=$(cd c && lake build 2>&1); has "$out" "Built P.A"; has "$out" "Built P.B"
printf '%s\n' "$out" | grep -q "Built P.C" && fail "C rebuilt"

# a different toolchain file: nothing valid
mkdir d; cp -R a/P a/lakefile.lean a/lake-manifest.json d/; echo "leanprover/lean4:v0.0.0" > d/lean-toolchain
out=$(cd d && "$M" build-cache get --dir "$T/cache"); has "$out" "0 valid"

# a corrupt blob is reported and not written
mkdir e; cp -R a/P a/lean-toolchain a/lakefile.lean a/lake-manifest.json e/
for f in "$T"/cache/blobs/*/*; do chmod u+w "$f"; printf 'x' >> "$f"; done
#   the machine's cache (docs/disk.md) still has checked copies: they are used, not the corrupt ones
out=$(cd e && "$M" build-cache get --dir "$T/cache")
cmp -s e/.lake/build/lib/lean/P/C.olean a/.lake/build/lib/lean/P/C.olean || fail "a corrupt blob was placed"
#   both caches corrupt: nothing is placed
for f in "$MOCHI_CACHE"/blobs/*/*; do chmod u+w "$f"; printf 'x' >> "$f"; done
mkdir e2; cp -R a/P a/lean-toolchain a/lakefile.lean a/lake-manifest.json e2/
set +e; out=$(cd e2 && "$M" build-cache get --dir "$T/cache"); rc=$?; set -e
[ "$rc" = 1 ] || fail "corrupt blobs: exit $rc"; has "$out" "0 placed"
[ -d e2/.lake ] && [ -n "$(find e2/.lake -name '*.olean')" ] && fail "corrupt blob written"

# hostile index lines (bad key, garbage) are ignored
printf 'R deadbeef 0 0 1 lib/lean/P/C.olean 00\ngarbage\n' >> "$T/cache/index"
out=$(cd e && "$M" build-cache get --dir "$T/cache" 2>&1 || true); has "$out" "3 valid"

# C15a-R1: a module with a warning embeds its absolute source path in its .olean, so a
# build from scratch in another directory is not put on top of the cache's outputs
# (its dependents would be rebuilt by every fresh workspace that gets them)
C2="$T/cache2"; mkdir -p w1/Q
for d in w1 far/away/w2; do mkdir -p $d/Q; echo "$TC" > $d/lean-toolchain
  printf 'import Lake\nopen Lake DSL\npackage q\n@[default_target] lean_lib Q where roots := #[`Q.A, `Q.B]\n' > $d/lakefile.lean
  printf 'theorem t (n : Nat) (h : n = n) : n = n := rfl\ndef a : Nat := 1\n' > $d/Q/A.lean
  printf 'import Q.A\ndef b : Nat := a + 1\n' > $d/Q/B.lean; done
(cd w1 && lake build >/dev/null 2>&1 && "$M" build-cache put --dir "$C2" >/dev/null) || fail "w1"
printf 'import Q.A\ndef b : Nat := a + 2\n' > far/away/w2/Q/B.lean
(cd far/away/w2 && lake build >/dev/null 2>&1) || fail "w2 build"
cmp -s w1/.lake/build/lib/lean/Q/A.olean far/away/w2/.lake/build/lib/lean/Q/A.olean && fail "expected A.olean to embed its path"
out=$(cd far/away/w2 && "$M" build-cache put --dir "$C2"); has "$out" "0 new records"; has "$out" "2 build steps left out"
#   started from the cache: the dependent is added, and a fresh copy rebuilds nothing
mkdir w3; cp -R far/away/w2/Q far/away/w2/lean-toolchain far/away/w2/lakefile.lean far/away/w2/lake-manifest.json w3/
(cd w3 && "$M" build-cache get --dir "$C2" >/dev/null && lake build >/dev/null 2>&1) || fail "w3"
out=$(cd w3 && "$M" build-cache put --dir "$C2"); has "$out" "1 new records"
mkdir w4; cp -R w3/Q w3/lean-toolchain w3/lakefile.lean w3/lake-manifest.json w4/
out=$(cd w4 && "$M" build-cache get --dir "$C2"); has "$out" "2 valid"
out=$(cd w4 && lake build 2>&1); printf '%s\n' "$out" | grep -q "Built Q\." && fail "rebuilt after get (C15a-R1): $out"

out=$("$M" build-cache frob 2>&1 || true); has "$out" "usage: mochi build-cache"
echo "build_cache_test: ok"
