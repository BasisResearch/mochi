#!/bin/sh
# Cheap workspaces and build outputs from the per-machine object cache
# (Mochi/Shell/Cas.lean, docs/disk.md). The statement tested: a workspace's files
# equal its base snapshot plus its edits, however they are materialized (clone,
# hard link, copy), and no workspace's edit reaches another workspace or the cache.
# Usage: tools/disk_test.sh   (after `lake build mochi`)
. "$(dirname "$0")/fuzz/checked_store.sh"
set -eu
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin; M=$B/mochi
T=$(mktemp -d); trap 'chmod -R u+w "$T" 2>/dev/null; rm -rf "$T"' EXIT
export MOCHI_CACHE=$T/cache
fail() { echo "FAIL: $*"; exit 1; }
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }

# every file of workspace W equals `mochi show --at BASE`, and nothing else is there
same_as_base() {
  w=$1; n=$(cat ws/$w/.mochi/base)
  $M show --at "$n" | while read -r p; do
    $M show --at "$n" "$p" > "$T/want" 2>/dev/null
    cmp -s "$T/want" "ws/$w/$p" || fail "$w/$p differs from change $n"
  done
  want=$($M show --at "$n" | sort); got=$(cd ws/$w && find . -type f ! -path './.mochi/*' | sed 's|^\./||' | sort)
  [ "$want" = "$got" ] || fail "$w has other files than change $n"
}

mkdir -p "$T/s/src/d" && cd "$T/s"
head -c 3000000 /dev/urandom | base64 > src/big.txt          # ~4 MB, cloned
printf 'small\n' > src/d/small.txt                            # under minClone: written
seq 1 5000 > src/d/mid.txt                                    # ~24 KB, cloned
mkdir empty
checked_store "$M" . empty
"$M" workspace new writer --base head
cp -R src/. ws/writer/
served_land . writer
base=$(cat ws/writer/.mochi/base)

# 1. a workspace is its base snapshot, by clone
$M workspace new a --base "$base" >/dev/null
same_as_base a
blob=$MOCHI_CACHE/blobs/$(sha ws/a/big.txt | cut -c1-2)/$(sha ws/a/big.txt)
[ -f "$blob" ] || fail "no blob for big.txt"
[ "$(sha "$blob")" = "$(basename "$blob")" ] || fail "blob is not its hash"
[ -w ws/a/big.txt ] || fail "a workspace file is not writable"
[ "$(stat -f %l ws/a/big.txt 2>/dev/null || stat -c %h ws/a/big.txt)" = 1 ] || fail "a workspace file is a hard link"
[ ! -e "$MOCHI_CACHE/blobs/$(sha ws/a/d/small.txt | cut -c1-2)/$(sha ws/a/d/small.txt)" ] || fail "a small file went to the cache"

# 2. many workspaces cost about nothing on a file system that clones
before=$(df -k . | awk 'NR==2 {print $3}')
for i in 1 2 3 4 5 6 7 8 9 10; do $M workspace new c$i --base "$base" >/dev/null; done
after=$(df -k . | awk 'NR==2 {print $3}')
used=$(( (after - before) / 1024 ))
echo "10 workspaces of a 4 MB file: ${used} MB of disk"
[ "$used" -lt 20 ] || echo "note: this file system does not share clones (${used} MB for 40 MB)"
for i in 1 2 3 4 5 6 7 8 9 10; do same_as_base c$i; done

# 3. editing one workspace changes no other workspace and not the cache
printf 'edit\n' >> ws/a/big.txt
sed -i.bak 's/^1$/one/' ws/a/d/mid.txt && rm ws/a/d/mid.txt.bak
same_as_base c1
[ "$(sha "$blob")" = "$(basename "$blob")" ] || fail "an edit reached the cache"

# 4. land the edits: a new workspace on the head is the base plus those edits
served_land . a >/dev/null
$M workspace new b --base head >/dev/null
same_as_base b
cmp -s ws/a/big.txt ws/b/big.txt || fail "b lacks a's edit to big.txt"
cmp -s ws/a/d/mid.txt ws/b/d/mid.txt || fail "b lacks a's edit to mid.txt"

# 5. a damaged blob is never used: it is checked and replaced
chmod u+w "$blob"; printf 'x' >> "$blob"
$M workspace new e --base "$base" >/dev/null
same_as_base e
[ "$(sha "$blob")" = "$(basename "$blob")" ] || fail "the damaged blob was not replaced"

# 6. the same files with cloning off, and on a file system that cannot clone
MOCHI_CAS=0 $M workspace new f --base "$base" >/dev/null; same_as_base f
MOCHI_CAS_NOCLONE=1 $M workspace new g --base "$base" >/dev/null; same_as_base g
diff -r -x .mochi ws/e ws/f >/dev/null || fail "cloned and copied workspaces differ"
diff -r -x .mochi ws/f ws/g >/dev/null || fail "copied and fallback workspaces differ"
[ "$(stat -f %l ws/g/big.txt 2>/dev/null || stat -c %h ws/g/big.txt)" = 1 ] || fail "a workspace file was hard-linked"

# 7. refresh and resolve materialize through the same path
printf 'more\n' >> ws/c2/d/small.txt
$M refresh c2 >/dev/null 2>&1 || true
cmp -s ws/c2/big.txt ws/b/big.txt || fail "refresh did not bring main's big.txt"
grep -q more ws/c2/d/small.txt || fail "refresh lost c2's edit"

# 9. workspace status: clean exactly when the files are the base change's
st() { $M workspace status "$1" --json; }
st c3 | grep -q '"clean":true' || fail "an untouched workspace is not clean: $(st c3)"
st a | grep -q '"clean":true' || fail "a workspace that landed everything is not clean: $(st a)"
st c2 | grep -q '"clean":false' || fail "a workspace with an edit is clean"
st c2 | grep -q '"changed":\["d/small.txt"\]' || fail "status misses the edit: $(st c2)"
echo new > ws/c4/new.txt; rm ws/c4/d/mid.txt
st c4 | grep -q '"added":\["new.txt"\],"removed":\["d/mid.txt"\]' || fail "status misses added/removed: $(st c4)"

# 10. the floor: workspace new refuses before writing anything
out=$(MOCHI_DISK_FLOOR=1000000G $M workspace new z --base "$base" 2>&1) && fail "workspace new ignored the floor"
echo "$out" | grep -q "below the floor" || fail "no clear message: $out"
[ ! -e ws/z ] || fail "a refused workspace was made"
MOCHI_DISK_FLOOR=0 $M workspace new z --base "$base" >/dev/null || fail "floor 0 should be off"
$M status | grep -q "object cache" || fail "status has no cache line"

# 11. gc: removes what is all on main (after the grace), strips build outputs of idle
#     workspaces with unlanded edits, never their sources unless asked
mkdir -p ws/c2/spec/.lake/build && head -c 100000 /dev/urandom > ws/c2/spec/.lake/build/x.olean
$M workspace gc --grace 0 --dry-run >/dev/null
[ -d ws/c3 ] || fail "dry run removed a workspace"
$M workspace gc --grace 0 > "$T/gc.out"
[ ! -e ws/c3 ] && [ ! -e ws/a ] && [ ! -e ws/z ] || fail "gc kept a workspace with no edits: $(cat "$T/gc.out")"
[ -d ws/c2 ] && [ -d ws/c4 ] || fail "gc removed a workspace with edits"
[ -e ws/c2/spec/.lake ] || fail "gc stripped a workspace used recently"
$M workspace gc --grace 0 --idle 0 >/dev/null
[ ! -e ws/c2/spec/.lake ] || fail "gc kept the build outputs of an idle workspace"
grep -q more ws/c2/d/small.txt || fail "gc lost an unlanded edit"
$M workspace gc --grace 0 --idle 0 --discard-unlanded >/dev/null
[ ! -e ws/c2 ] || fail "--discard-unlanded kept the workspace"
grep -q '"event":"workspace_rm","workspace":"c3"' .mochi/events.jsonl || fail "gc did not record workspace_rm"

# 12. workspace list: what the event log knows, and what is stale
$M workspace new keep --base "$base" >/dev/null
$M workspace list --json | grep -q '"workspace":"keep"' || fail "list misses a workspace"
$M workspace list --json | grep -q '"workspace":"c3"' && fail "list shows a removed workspace"
$M workspace list --idle 0 --json | grep -q '"stale":\[.*"keep"' || fail "idle 0 should make every workspace stale"
# the server's list, as the forge site publishes it (`workspaces.json`), read with --remote
mkdir -p "$T/site/mochi" && $M workspace list --json > "$T/site/mochi/workspaces.json"
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$B/../../../../tools/remote/free_port.py")
(cd "$T/site" && exec python3 -m http.server "$PORT" --bind 127.0.0.1 >/dev/null 2>&1) & SRV=$!
sleep 1
got=$($M workspace list --idle 0 --json --remote "http://127.0.0.1:$PORT"); kill $SRV
echo "$got" | grep -q '"workspace":"keep"' || fail "remote list misses a workspace: $got"
echo "$got" | grep -q '"stale":\[.*"keep"' || fail "remote list: idle 0 should make keep stale: $got"

# 8. build outputs: put adds them to the machine's cache by clone, get places them
if command -v lake >/dev/null; then
  P=$T/pkg; mkdir -p "$P" && cd "$P"
  printf 'import Lake\nopen Lake DSL\npackage t\n@[default_target]\nlean_lib T\n' > lakefile.lean
  cp "$B/../../../lean-toolchain" .
  for i in $(seq 1 300); do echo "def d$i : Nat := $i"; done > T.lean
  lake build >/dev/null 2>&1 || fail "lake build"
  $M build-cache put --no-build >/dev/null || fail "build-cache put"
  for mode in clone link; do
    Q=$T/pkg-$mode; mkdir -p "$Q"; (cd "$P" && cp lakefile.lean lean-toolchain lake-manifest.json T.lean "$Q"); cd "$Q"
    if [ $mode = link ]; then export MOCHI_CAS_NOCLONE=1; fi
    $M build-cache get --dir "$MOCHI_CACHE" >/dev/null || fail "build-cache get ($mode)"
    unset MOCHI_CAS_NOCLONE
    cmp -s "$P/.lake/build/lib/lean/T.olean" .lake/build/lib/lean/T.olean || fail "olean differs ($mode)"
    out=$(lake build 2>&1); echo "$out" | grep -q "Built T\b" && fail "get did not fill the build ($mode): $out"
    links=$(stat -f %l .lake/build/lib/lean/T.olean 2>/dev/null || stat -c %h .lake/build/lib/lean/T.olean)
    if [ $mode = link ]; then [ "$links" -gt 1 ] || fail "fallback did not hard-link the olean"
    else [ "$links" = 1 ] || fail "a clone is a hard link"; fi
    # a rebuild replaces the output and leaves the cache alone
    echo 'def extra : Nat := 0' >> T.lean
    lake build >/dev/null 2>&1 || fail "rebuild over placed outputs ($mode)"
    for f in $(find "$MOCHI_CACHE/blobs" -type f); do
      [ "$(sha "$f")" = "$(basename "$f")" ] || fail "a rebuild changed a cache blob ($mode)"
    done
  done
fi
echo "disk: ok"
