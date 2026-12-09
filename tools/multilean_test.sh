#!/bin/sh
# End-to-end check of C29 (docs/multi-lean.md) on small Lake packages, with the spec's
# pinned Lean and, if installed, $MOCHI_LEAN_NEXT (default leanprover/lean4:v4.35.0):
#   1. entries are keyed by the Lean that built them: the same tree under another Lean
#      (ELAN_TOOLCHAIN, so even the lean-toolchain text is unchanged) uses none of them;
#   2. a git dependency under .lake/packages is one cache step: a fresh copy gets its
#      outputs and Lake rebuilds nothing; a different checked-out revision uses none;
#   3. build-cache gc: a big budget keeps everything; budget 0 (nothing pinned) drops
#      every entry and deletes their blobs, but never a blob no entry names;
#   4. toolchain gc (a fake ELAN_HOME): in-use toolchains stay, unused ones go least
#      recently used first, down to the budget;
#   5. toolchain leanfacts: a directory of builds per toolchain gives the one for the
#      workspace's Lean, or none.
# Usage: tools/multilean_test.sh (after `lake build mochi`; needs lake, git on PATH).
set -e
M=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin/mochi
TC=$(cat "$(dirname "$0")/../spec/lean-toolchain")
NEXT=${MOCHI_LEAN_NEXT:-leanprover/lean4:v4.35.0}
T=$(mktemp -d); trap 'chmod -R u+w "$T"; rm -rf "$T"' EXIT; cd "$T"
export MOCHI_CACHE="$T/machine-cache"   # never the real per-machine cache
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
installed() { elan toolchain list 2>/dev/null | sed 's/ .*//' | grep -qx "$1"; }

# --- 1. toolchains -----------------------------------------------------------------------
mkdir -p a/P
echo "$TC" > a/lean-toolchain
cat > a/lakefile.lean <<'EOF'
import Lake
open Lake DSL
package p
@[default_target] lean_lib P where roots := #[`P.A, `P.B]
EOF
echo 'def a : Nat := 1' > a/P/A.lean
printf 'import P.A\ndef b : Nat := a + 1\n' > a/P/B.lean
(cd a && lake build >/dev/null 2>&1) || fail "build a"
out=$(cd a && "$M" build-cache put --dir "$T/cache"); has "$out" "2 new records"
mkdir b; cp -R a/P a/lean-toolchain a/lakefile.lean a/lake-manifest.json b/
out=$(cd b && "$M" build-cache get --dir "$T/cache"); has "$out" "2 valid"
# entries from before C29 (no @toolchain input, keys recomputed as such a client wrote them)
# name no Lean, so get must not use them where the Lean is known (tcPlan_toolchain)
mkdir -p "$T/oldcache"; cp -R "$T/cache/blobs" "$T/oldcache/"
python3 - "$T/cache/index" "$T/oldcache/index" <<'PY'
import hashlib, sys
rk = {}; out = []
for l in open(sys.argv[1]).read().split("\n"):
    t = l.split(" ")
    if t[0] != "R": continue
    ni = int(t[2]); ins = [(t[3 + 2*i], t[4 + 2*i]) for i in range(ni)]
    j = 3 + 2*ni; nd = int(t[j]); deps = [rk[d] for d in t[j+1:j+1+nd]]; rest = t[j+1+nd:]
    ins = [x for x in ins if x[0] != "@toolchain"]
    text = "".join(f"i {p} {h}\n" for p, h in ins) + "".join(f"d {d}\n" for d in deps)
    k = hashlib.sha256(text.encode()).hexdigest(); rk[t[1]] = k
    out.append(" ".join(["R", k, str(len(ins))] + [y for x in ins for y in x] + [str(nd)] + deps + rest))
open(sys.argv[2], "w").write("\n".join(out) + "\n")
PY
mkdir old; cp -R a/P a/lean-toolchain a/lakefile.lean a/lake-manifest.json old/
out=$(cd old && "$M" build-cache get --dir "$T/oldcache"); has "$out" "2 records, 0 valid"
if installed "$NEXT"; then
  mkdir n; cp -R a/P a/lean-toolchain a/lakefile.lean a/lake-manifest.json n/
  out=$(cd n && ELAN_TOOLCHAIN="$NEXT" "$M" build-cache get --dir "$T/cache"); has "$out" "0 valid"
  (cd n && ELAN_TOOLCHAIN="$NEXT" lake build >/dev/null 2>&1) || fail "build under $NEXT"
  out=$(cd n && ELAN_TOOLCHAIN="$NEXT" "$M" build-cache put --dir "$T/cache"); has "$out" "2 new records"
  # both Leans' entries now coexist; each tree gets only its own
  out=$(cd b && "$M" build-cache get --dir "$T/cache"); has "$out" "4 records, 2 valid"
  mkdir n2; cp -R a/P a/lean-toolchain a/lakefile.lean a/lake-manifest.json n2/
  out=$(cd n2 && ELAN_TOOLCHAIN="$NEXT" "$M" build-cache get --dir "$T/cache"); has "$out" "2 valid"
  out=$(cd n2 && ELAN_TOOLCHAIN="$NEXT" lake build 2>&1); printf '%s\n' "$out" | grep -q "Built P\." && fail "rebuilt under $NEXT: $out"
else
  echo "multilean_test: $NEXT not installed; toolchain separation checked by text only"
fi

# --- 2. a git dependency -----------------------------------------------------------------
mkdir -p q/Q && cd q
echo "$TC" > lean-toolchain
cat > lakefile.lean <<'EOF'
import Lake
open Lake DSL
package q
@[default_target] lean_lib Q where roots := #[`Q.X]
EOF
echo 'def qx : Nat := 7' > Q/X.lean
git init -q && git add -A && git -c user.email=t@t -c user.name=t commit -qm one
cd "$T"
# a second package: each package must get its own cache entry
mkdir -p q2/Q2 && cd q2
echo "$TC" > lean-toolchain
cat > lakefile.lean <<'EOF'
import Lake
open Lake DSL
package q2
@[default_target] lean_lib Q2 where roots := #[`Q2.Z]
EOF
echo 'def qz : Nat := 9' > Q2/Z.lean
git init -q && git add -A && git -c user.email=t@t -c user.name=t commit -qm one && git branch -M master
cd "$T"
mkdir -p r/R
echo "$TC" > r/lean-toolchain
cat > r/lakefile.lean <<EOF
import Lake
open Lake DSL
package r
require q from git "file://$T/q" @ "master"
require q2 from git "file://$T/q2" @ "master"
@[default_target] lean_lib R where roots := #[\`R.Y]
EOF
printf 'import Q.X\nimport Q2.Z\ndef ry : Nat := qx + qz\n' > r/R/Y.lean
(cd q && git branch -M master)
(cd r && lake update >/dev/null 2>&1 && lake build >/dev/null 2>&1) || fail "build r"
out=$(cd r && "$M" build-cache put --dir "$T/cache"); has "$out" "(2 packages)"
mkdir r2; cp -R r/R r/lean-toolchain r/lakefile.lean r/lake-manifest.json r2/
(cd r2 && lake env true >/dev/null 2>&1) || fail "clone deps in r2"   # Lake clones q at the manifest's rev
[ -d r2/.lake/packages/q/.lake/build ] && fail "r2 has q's build before get"
out=$(cd r2 && "$M" build-cache get --dir "$T/cache"); has "$out" "0 missing"
[ -f r2/.lake/packages/q/.lake/build/lib/lean/Q/X.olean ] || fail "q's olean not placed"
[ -f r2/.lake/packages/q2/.lake/build/lib/lean/Q2/Z.olean ] || fail "q2's olean not placed (packages sharing a key?)"
out=$(cd r2 && lake build 2>&1); printf '%s\n' "$out" | grep -q "Built" && fail "rebuilt after get: $out"
# another revision of q checked out: q's entry is not used
(cd q && echo 'def qx : Nat := 8' > Q/X.lean && git -c user.email=t@t -c user.name=t commit -qam two)
mkdir r3; cp -R r/R r/lean-toolchain r/lakefile.lean r3/
(cd r3 && lake update >/dev/null 2>&1) || fail "update r3"
out=$(cd r3 && "$M" build-cache get --dir "$T/cache")
[ -f r3/.lake/packages/q/.lake/build/lib/lean/Q/X.olean ] && fail "q's olean placed for another revision"
[ -f r3/.lake/packages/q2/.lake/build/lib/lean/Q2/Z.olean ] && fail "q2's olean placed though q moved (pins are all or nothing)"

# --- 3. build-cache gc -------------------------------------------------------------------
n0=$(wc -l < cache/index | tr -d " ")
mkdir -p cache/blobs/ff && echo stray > cache/blobs/ff/ffstray   # a blob no entry names
out=$("$M" build-cache gc --dir "$T/cache" --budget 10G); has "$out" "$n0 records -> $n0"
out=$("$M" build-cache gc --dir "$T/cache" --budget 0 --pin-hours 0 --dry-run); has "$out" "-> 0;"
[ "$(wc -l < cache/index | tr -d " ")" = "$n0" ] || fail "dry run changed the index"
out=$("$M" build-cache gc --dir "$T/cache" --budget 0 --pin-hours 0); has "$out" "-> 0;"
[ -s cache/index ] && fail "index not emptied"
[ -f cache/blobs/ff/ffstray ] || fail "gc deleted a blob no entry names"
left=$(find cache/blobs -type f ! -name ffstray | wc -l | tr -d ' ')
[ "$left" = 0 ] || fail "$left blobs of dropped entries left"
out=$(cd b && "$M" build-cache get --dir "$T/cache"); has "$out" "0 valid"
# recently used entries are pinned: a 0 budget keeps them
out=$(cd a && "$M" build-cache put --dir "$T/cache"); has "$out" "2 new records"
out=$("$M" build-cache gc --dir "$T/cache" --budget 0); has "$out" "2 records -> 2"

# --- 4. toolchain gc ---------------------------------------------------------------------
E=$T/elan; mkdir -p $E/toolchains/x--y---v1 $E/toolchains/x--y---v2 $E/toolchains/x--y---v3 roots/w
for v in 1 2 3; do head -c 1048576 /dev/zero > $E/toolchains/x--y---v$v/blob; done
echo "x/y:v2" > roots/w/lean-toolchain                     # v2 in use
printf 'x/y:v1 %s\nx/y:v3 %s\n' 2000000000000 1000000000000 > "$T/toolchains-used"   # v1 newer than v3
out=$(ELAN_HOME=$E "$M" toolchain status --root roots); has "$out" "x--y---v2: 1 MB, in use"
out=$(ELAN_HOME=$E "$M" toolchain gc --budget 2M --root roots); has "$out" "removing x--y---v3"
[ -d $E/toolchains/x--y---v3 ] && fail "v3 not removed"
[ -d $E/toolchains/x--y---v1 ] || fail "v1 removed"
out=$(ELAN_HOME=$E "$M" toolchain gc --budget 0 --root roots); has "$out" "removing x--y---v1"
[ -d $E/toolchains/x--y---v2 ] || fail "the toolchain in use was removed"

# --- 5. leanfacts per toolchain ------------------------------------------------------------
H=$(cd a && lean --githash)
mkdir -p lf/$H lf/0000000000000000000000000000000000000000
printf '#!/bin/sh\n' > lf/$H/leanfacts; cp lf/$H/leanfacts lf/0000000000000000000000000000000000000000/
chmod +x lf/*/leanfacts
out=$(MOCHI_LEANFACTS=$T/lf "$M" toolchain leanfacts "$T/a"); has "$out" "lf/$H/leanfacts"
rm -r lf/$H
out=$(MOCHI_LEANFACTS=$T/lf "$M" toolchain leanfacts "$T/a" 2>&1 || true); has "$out" "no leanfacts built for this workspace's Lean"
# --- 6. outputs Lean replaces, not rewrites (Cas.linkSafe) ------------------------------------
# a rebuild over hard-linked outputs must leave the linked blob as it was
mkdir -p ls/L && cd ls
echo "$TC" > lean-toolchain
cat > lakefile.lean <<'EOF'
import Lake
open Lake DSL
package l
@[default_target] lean_lib L where roots := #[`L.M]
EOF
printf 'module\npublic def lm : Nat := 1\n' > L/M.lean
lake build >/dev/null 2>&1 || fail "build ls"
mkdir -p "$T/blobs6"
for ext in olean ilean olean.private olean.server ir ir.sig c; do
  case $ext in c) f=.lake/build/ir/L/M.c;; *) f=.lake/build/lib/lean/L/M.$ext;; esac
  [ -f "$f" ] || continue
  cp "$f" "$T/blobs6/M.$ext"; chmod a-w "$T/blobs6/M.$ext"; ln -f "$T/blobs6/M.$ext" "$f"
  cksum < "$T/blobs6/M.$ext" > "$T/blobs6/M.$ext.sum"
done
printf 'module\npublic def lm : Nat := 2\n' > L/M.lean
lake build >/dev/null 2>&1 || fail "rebuild over linked outputs"
for s in "$T"/blobs6/*.sum; do
  b=${s%.sum}
  [ "$(cksum < "$b")" = "$(cat "$s")" ] || fail "Lean wrote into a linked $(basename "$b") (not link-safe)"
done
n=$(ls "$T"/blobs6/*.sum | wc -l | tr -d ' ')
[ "$n" -ge 6 ] || fail "only $n output kinds found to test"
cd "$T"
echo "multilean_test: ok"
