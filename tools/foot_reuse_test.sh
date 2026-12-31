#!/bin/sh
# C31-G7: the footprint tables kept from a previous boot answer exactly as
# tables rebuilt from the store do.
#
# The mapped daemon writes its writer tables into .mochi/footprint with a stamp
# saying which store files they were written from (Mochi/Disk/FootStamp.lean).
# A later boot of the same store keeps them and reads the changes after their
# base as the delta. `Disk.reuse_written` proves the kept tables are the tables
# a rebuild would write; this checks the daemon end to end: every read a client
# can ask for must come back byte for byte the same from
#   1. a boot that rebuilt the tables,
#   2. a boot that kept them (the stamp matched, no landing in between),
#   3. a boot that kept them with landings in between (a non-empty delta),
# and the third is also compared with a boot of the same store whose footprint
# directory was deleted, i.e. a rebuild from nothing.
# Usage: tools/foot_reuse_test.sh   (after `lake build mochi mochid`)
. "$(dirname "$0")/fuzz/checked_store.sh"
set -eu
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi; D=$B/mochid
T=$(mktemp -d); PID=
cleanup() { if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || true; wait "$PID" 2>/dev/null || true; fi; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "FAIL: $1"; exit 1; }
# C27-R-daemon-crash-flake: a derived port (PORT + N) is not free just because PORT
# was; a helper server bound to one failed with EADDRINUSE about once in nine runs.
PORT=$(python3 "$R/tools/remote/free_port.py")

# a store with a handful of changes over a few files
mkdir -p "$T/S" "$T/src/a" "$T/src/b"
printf 'line 1\n' > "$T/src/a/f1.txt"
printf 'other 1\n' > "$T/src/b/g1.txt"
checked_store "$M" "$T/S" "$T/src"
(cd "$T/S" && "$M" workspace new writer --base head >/dev/null)
for i in 2 3 4 5 6; do
  printf 'line %s\n' "$i" > "$T/S/ws/writer/a/f$i.txt"
  printf 'other %s\n' "$i" > "$T/S/ws/writer/b/g$i.txt"
  (cd "$T/S" && "$M" land --agent "a$i" --intent "change $i" writer > /dev/null)
done

serve() {                      # serve LABEL: boot the mapped daemon, wait for ready
  PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
  rm -f "$T/$1.log"
  # `exec`, so `$!` is the daemon itself: killing a shell around it would leave
  # the daemon holding the store and the next boot waiting for the lock.
  (cd "$T/S" && exec $D serve --port $PORT --plan-pool 2 --read-soft-ms 1000 > "$T/$1.log" 2>&1) &
  PID=$!
  i=0
  while [ $i -lt 900 ]; do grep -q "ready on" "$T/$1.log" 2>/dev/null && break; sleep 0.1; i=$((i+1)); done
  grep -q "ready on" "$T/$1.log" || {
    echo "--- $1: pid $PID alive: $(kill -0 "$PID" 2>/dev/null && echo yes || echo no)"
    cat "$T/$1.log" 2>/dev/null
    fail "$1: the daemon did not come up (port $PORT)"
  }
  [ "$(grep -c '^mochid: boot cache locator/index:' "$T/$1.log")" = 1 ] || fail "$1: locator outcome count"
  [ "$(grep -c '^mochid: boot cache text index:' "$T/$1.log")" = 1 ] || fail "$1: text outcome count"
  grep -q 'wall_ms=' "$T/$1.log" || fail "$1: no cache timing"
  grep -Eq 'footprint phase (reader indexes|metadata): at_ms=[0-9]+' "$T/$1.log" || fail "$1: no daemon-clock reader-index phase"
}
stop() {                       # stop it and wait until it has let the store go
  [ -n "$PID" ] || return 0
  kill "$PID" 2>/dev/null || true
  i=0
  while [ $i -lt 400 ]; do
    st=$(ps -o stat= -p "$PID" 2>/dev/null || true)
    case "$st" in ""|*Z*) break;; esac
    sleep 0.05; i=$((i+1))
  done
  kill -9 "$PID" 2>/dev/null || true
  wait "$PID" 2>/dev/null || true
  PID=
}

answers() {                    # answers FILE: every read a client can ask for
  f=$1
  : > "$f"
  for q in changes files conflicts bundle histories raws; do
    printf '== %s\n' "$q" >> "$f"
    curl -fsS --max-time 60 "$URL/api/forge/$q" >> "$f" || fail "$q failed"
    printf '\n' >> "$f"
  done
  for p in a/f1.txt a/f6.txt b/g3.txt; do
    printf '== blame %s\n' "$p" >> "$f"
    curl -fsS --max-time 60 "$URL/api/forge/blame/$p" >> "$f" || fail "blame $p failed"
    printf '\n== raw %s\n' "$p" >> "$f"
    curl -fsS --max-time 60 "$URL/api/forge/raw/$p" >> "$f" || fail "raw $p failed"
    printf '\n== history %s\n' "$p" >> "$f"
    curl -fsS --max-time 60 "$URL/api/forge/history/$p" >> "$f" || fail "history $p failed"
    printf '\n' >> "$f"
  done
  for c in 1 3 6; do
    printf '== change %s\n' "$c" >> "$f"
    curl -fsS --max-time 60 "$URL/api/forge/change/$c" >> "$f" || fail "change $c failed"
    printf '\n' >> "$f"
  done
  printf '== tree\n' >> "$f"
  curl -fsS --max-time 60 "$URL/api/forge/tree/a" >> "$f" || fail "tree failed"
}

# ---- 1. the tables are rebuilt and stamped ----
rm -rf "$T/S/.mochi/footprint"
serve first
grep -q "footprint phase stamped tables" "$T/first.log" ||
  grep -q "stamped tables" "$T/first.log" || true
[ -f "$T/S/.mochi/footprint/stamp" ] || fail "no stamp was written"
answers "$T/one.txt"
stop
grep -q "boot cache locator/index: rebuilt:" "$T/first.log" || fail "no cold locator rebuild"
grep -q "boot cache text index: rebuilt:" "$T/first.log" || fail "no cold text rebuild"
mkdir "$T/prefix6"
cp "$T/S/.mochi/objects" "$T/S/.mochi/log" "$T/prefix6/"
cp "$T/S/.mochi/footprint/index" "$T/cold-index"
cp "$T/S/.mochi/footprint/text-index" "$T/cold-text"
cp "$T/S/.mochi/footprint/boot-index-stamp-v1" "$T/stamp6"
echo "rebuilt: the tables are written and stamped"

# ---- 2. the next boot keeps them, and answers the same ----
CACHED_TEXT_INODE=$(stat -c %i "$T/S/.mochi/footprint/text-index")
CACHED_LOCS_INODE=$(stat -c %i "$T/S/.mochi/footprint/boot-index-v1")
serve second
[ "$(stat -c %i "$T/S/.mochi/footprint/text-index")" = "$CACHED_TEXT_INODE" ] || fail "warm text cache was rewritten"
[ "$(stat -c %i "$T/S/.mochi/footprint/boot-index-v1")" = "$CACHED_LOCS_INODE" ] || fail "warm locator cache was rewritten"
grep -q "kept the stamped base" "$T/second.log" ||
  fail "the second boot did not keep the tables: $(grep footprint "$T/second.log" | head -3)"
grep -q "boot cache locator/index: reused: saved proposal checked against mandatory scan" "$T/second.log" || fail "locator cache was not kept"
grep -q "boot cache text index: reused: saved proposal checked in place" "$T/second.log" || fail "text cache was not kept"
cmp "$T/cold-index" "$T/S/.mochi/footprint/index" || fail "warm index bytes changed"
cmp "$T/cold-text" "$T/S/.mochi/footprint/text-index" || fail "warm text bytes changed"
answers "$T/two.txt"
stop
cmp -s "$T/one.txt" "$T/two.txt" || fail "kept tables answer differently from rebuilt ones"
echo "kept: the stamp matched and every read is byte for byte the rebuilt one's"

# ---- 3. with landings in between: the delta ----
for i in 7 8; do
  printf 'line %s\n' "$i" > "$T/S/ws/writer/a/f$i.txt"
  printf 'appended %s\n' "$i" >> "$T/S/ws/writer/b/g1.txt"
  (cd "$T/S" && "$M" land --agent "a$i" --intent "change $i" writer > /dev/null)
done
serve third
grep -q "kept the stamped base" "$T/third.log" ||
  fail "the boot after two landings did not keep the tables: $(grep footprint "$T/third.log" | head -3)"
grep -q "in the delta" "$T/third.log" || fail "no delta was reported"
grep -q "boot cache locator/index: reused: extended proposal checked against mandatory scan" "$T/third.log" || fail "locator cache was not extended"
grep -q "boot cache text index: reused: extended proposal checked in place" "$T/third.log" || fail "text cache was not extended"
cp "$T/S/.mochi/footprint/index" "$T/delta-index"
cp "$T/S/.mochi/footprint/text-index" "$T/delta-text"
mkdir "$T/prefix8"
cp "$T/S/.mochi/objects" "$T/S/.mochi/log" "$T/prefix8/"
answers "$T/three.txt"
stop
echo "delta: two landings later the tables are still kept"

# ---- 4. ... and that is what a rebuild from nothing answers ----
rm -rf "$T/S/.mochi/footprint"
serve fourth
grep -q "kept the stamped base" "$T/fourth.log" && fail "a deleted footprint directory was 'kept'"
answers "$T/four.txt"
stop
cmp -s "$T/three.txt" "$T/four.txt" ||
  fail "kept tables with a delta answer differently from a full rebuild"
cmp "$T/delta-index" "$T/S/.mochi/footprint/index" || fail "delta locator/index differs from rebuild"
cmp "$T/delta-text" "$T/S/.mochi/footprint/text-index" || fail "delta text index differs from rebuild"
echo "delta vs rebuild: index bytes and every read are byte for byte the same"

# ---- 5. a stamp that does not describe the store is refused ----
serve fifth                                   # stamps again
stop
printf 'rubbish' > "$T/S/.mochi/footprint/stamp"
serve sixth
grep -q "kept the stamped base" "$T/sixth.log" && fail "a damaged stamp was accepted"
answers "$T/six.txt"
stop
cmp -s "$T/four.txt" "$T/six.txt" || fail "the rebuild after a damaged stamp answers differently"
echo "damaged stamp: rebuilt, and the answers are unchanged"

# Independent corruption and an interrupted publication (new data, old stamp)
# must miss the auxiliary cache, with exactly the rebuilt reader's replies.
for f in boot-index-v1 boot-index-stamp-v1 text-index boot-text-stamp-v1; do
  printf 'rubbish' > "$T/S/.mochi/footprint/$f"
  serve damaged
  case "$f" in
    boot-index*) grep -q "boot cache locator/index: rebuilt:" "$T/damaged.log" || fail "$f has no rebuild outcome";;
    *) grep -q "boot cache text index: rebuilt:" "$T/damaged.log" || fail "$f has no rebuild outcome";;
  esac
  grep -qE "rebuilt: (invalid stamp frame|cache payload hash)" "$T/damaged.log" || fail "$f lacks rejection reason"
  answers "$T/damaged.txt"
  stop
  cmp "$T/four.txt" "$T/damaged.txt" || fail "$f changed replies"
done
cp "$T/stamp6" "$T/S/.mochi/footprint/boot-index-stamp-v1"
serve interrupted
grep -q "cache payload hash mismatch" "$T/interrupted.log" || fail "mixed generations lack reason"
grep -q "boot cache locator/index: rebuilt:" "$T/interrupted.log" || fail "mixed cache generations accepted"
answers "$T/interrupted.txt"
stop
cmp "$T/four.txt" "$T/interrupted.txt" || fail "mixed generations changed replies"
echo "cache corruption and interrupted publication: rebuilt, identical replies"

# Alter structurally valid rows, then recompute both checksums and the frame.
# The old prefix/hash guards accept these proposals; exact canonical checking
# must reject them before the reader sees them.
for kind in index locator text; do
  (cd "$R/spec" && lake env lean --run ../tools/diag/c31-boot-reuse/forge-cache.lean     "$T/S/.mochi/footprint" "$kind")
  serve resealed
  grep -q "rejected noncanonical cache proposal" "$T/resealed.log" || fail "$kind semantic corruption was not rejected"
  answers "$T/resealed.txt"
  stop
  cmp "$T/four.txt" "$T/resealed.txt" || fail "$kind resealed corruption changed replies"
  cmp "$T/delta-index" "$T/S/.mochi/footprint/index" || fail "$kind noncanonical index survived"
  cmp "$T/delta-text" "$T/S/.mochi/footprint/text-index" || fail "$kind noncanonical text survived"
done
echo "resealed semantic corruption: rejected, canonical bytes and replies unchanged"
# A forged fold state with otherwise canonical bytes must never be carried
# forward: the old builder recomputes count/sorted/prev before publishing.
cp "$T/S/.mochi/footprint/boot-text-stamp-v1" "$T/canonical-text-stamp"
(cd "$R/spec" && lake env lean --run ../tools/diag/c31-boot-reuse/forge-cache.lean   "$T/S/.mochi/footprint" text-state)
serve forgedstate
answers "$T/forgedstate.txt"
stop
cmp "$T/four.txt" "$T/forgedstate.txt" || fail "forged text state changed replies"
cmp "$T/canonical-text-stamp" "$T/S/.mochi/footprint/boot-text-stamp-v1" || fail "forged text state survived validation"
echo "resealed text fold state: canonical state restored, identical replies"


# Rewind the private store while leaving newer caches behind, then grow it again.
# No production files are touched. Both prefixes must answer as fresh rebuilds.
cp "$T/prefix6/objects" "$T/prefix6/log" "$T/S/.mochi/"
serve rewind
grep -q "cache prefix beyond store end" "$T/rewind.log" || fail "rewind lacks locator reason"
grep -q "cache prefix bounds or delta limit" "$T/rewind.log" || fail "rewind lacks text reason"
grep -q "boot cache locator/index: rebuilt:" "$T/rewind.log" || fail "cache beyond store end accepted"
grep -q "boot cache text index: rebuilt:" "$T/rewind.log" || fail "text cache beyond store end accepted"
answers "$T/rewind.txt"
stop
cmp "$T/one.txt" "$T/rewind.txt" || fail "rewound store replies differ"
cp "$T/prefix8/objects" "$T/prefix8/log" "$T/S/.mochi/"
serve regrow
grep -q "boot cache locator/index: reused: extended proposal checked against mandatory scan" "$T/regrow.log" || fail "regrowth did not extend locator"
grep -q "boot cache text index: reused: extended proposal checked in place" "$T/regrow.log" || fail "regrowth did not extend texts"
answers "$T/regrow.txt"
stop
cmp "$T/four.txt" "$T/regrow.txt" || fail "regrown store replies differ"
echo "truncated prefix and regrowth: identical replies"
echo "footprint reuse: mismatches 0"
