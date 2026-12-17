#!/bin/sh
# C31-G7-mapped-indexes: the local client reads P5's mapped text index, and only
# ever when it is canonical.
#
# `.mochi/footprint/text-index` is written by `Mochid.prepareFootTexts`. The local
# client reads it (FootRead.textIndex) so that `Disk.textRead` answers a line id
# from a mapped span instead of decoding that line's owning change: on a
# 1,175-landing clone that is the difference between 13.3 s and over forty minutes
# for `workspace status --mapped`.
#
# It is read on a certificate, not on a stamp, so the three cases that matter are
#   1. canonical index present -> the mapped answers equal the loaded answers
#   2. index present but CORRUPT -> `Disk.verifyTextBytes` refuses it and the
#      answers are still the loaded answers, not wrong ones
#   3. no index at all          -> the answers are still the loaded answers
# Case 2 is the one a stamp-only check would get wrong. No suite reaches
# FootRead.textIndex otherwise: the loaded-vs-mapped client differential builds its
# store without a daemon, so no text index is ever written there.
# Usage: tools/foot_text_index_test.sh   (after `lake build mochi mochid`)
set -eu
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi; D=$B/mochid
[ -x "$M" ] || { echo "SKIP: mochi not built"; exit 0; }
[ -x "$D" ] || { echo "SKIP: mochid not built"; exit 0; }
T=$(mktemp -d); PID=
cleanup() {
  if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || true; wait "$PID" 2>/dev/null || true; fi
  rm -rf "$T"
}
trap cleanup EXIT
fail() { echo "FAIL: $1"; [ -f "$T/daemon.log" ] && tail -20 "$T/daemon.log"; exit 1; }
PORT=$((28000 + $$ % 7000))

# A store with several changes, so the live lines have several different owning
# changes -- which is the whole point of the index. Edits touch old lines and add
# new ones, and one file is left conflicted on main.
mkdir -p "$T/S" "$T/src/sub"
printf 'a1\na2\na3\n' > "$T/src/top.txt"
printf 'b1\nb2\n'     > "$T/src/sub/deep.txt"
printf 'base\n'       > "$T/src/sub/conf.txt"
cd "$T/S"
$M init >/dev/null
$M snapshot --agent setup --intent "the store" ../src >/dev/null
n=0
while [ $n -lt 4 ]; do
  n=$((n+1))
  $M workspace new e$n --base head >/dev/null
  printf 'a1\nedit-%s\na3\nadded-%s\n' "$n" "$n" > ws/e$n/top.txt
  printf 'b1\nb2\ndeep-%s\n' "$n" > ws/e$n/sub/deep.txt
  $M land e$n >/dev/null
done
for w in x y; do $M workspace new $w --base head >/dev/null; done
printf 'from x\n' > ws/x/sub/conf.txt
$M land x >/dev/null
printf 'from y\n' > ws/y/sub/conf.txt
set +e; $M land y >/dev/null 2>&1; set -e
$M conflicts 2>&1 | grep -q "conflicted file: sub/conf.txt" \
  || fail "the fixture has no open conflict on sub/conf.txt"

# a workspace with real edits, so status has lines to compare on both sides
$M workspace new w --base head >/dev/null
printf 'a1\nedit-4\nCHANGED\nadded-4\n' > ws/w/top.txt
P=sub/deep.txt

# The answers, from the loaded reader.
$M --no-mapped workspace status w > "$T/status.loaded" 2>&1 || fail "loaded status failed"
$M --no-mapped show "$P"          > "$T/show.loaded"   2>&1 || fail "loaded show failed"
$M --no-mapped log                > "$T/log.loaded"    2>&1 || fail "loaded log failed"
grep -q "CHANGED" "$T/status.loaded" || grep -q "M top.txt" "$T/status.loaded" \
  || fail "the loaded status reports no edit on top.txt: $(cat "$T/status.loaded")"
grep -q "deep-4" "$T/show.loaded" || fail "the loaded show does not read the file's last edit"

check() { # check LABEL
  for k in status show log; do
    case $k in
      status) $M workspace status w --mapped > "$T/$k.$1" 2>&1 || fail "$1: mapped $k failed: $(cat "$T/$k.$1")" ;;
      show)   $M show "$P" --mapped          > "$T/$k.$1" 2>&1 || fail "$1: mapped $k failed: $(cat "$T/$k.$1")" ;;
      log)    $M log --mapped                > "$T/$k.$1" 2>&1 || fail "$1: mapped $k failed: $(cat "$T/$k.$1")" ;;
    esac
    cmp -s "$T/$k.loaded" "$T/$k.$1" || {
      echo "--- loaded $k:"; cat "$T/$k.loaded"
      echo "--- mapped $k ($1):"; cat "$T/$k.$1"
      fail "$1: mapped $k does not match the loaded $k"
    }
  done
}

# 3. no index at all: K8g -- the client BUILDS and persists a canonical index on
# the first mapped run (absent only; see FootRead.buildTextIndex), so a fresh
# store no daemon has served does not decode every line's owning change. The
# answers still equal the loaded answers, and the index it left must be the
# canonical one the daemon would write (verifyTextBytes accepts it on re-read,
# which `check canonical` below exercises against the same file).
rm -rf .mochi/footprint
check none
[ -s .mochi/footprint/text-index ] || fail "K8g: the client did not build the absent text index"
# the client-built index is canonical: the daemon run below reuses it, and
# `check canonical` then compares the mapped answers read through it to loaded.

# the mapped daemon, once, to write the index
(cd "$T/S" && exec $D serve --port $PORT --footprint) > "$T/daemon.log" 2>&1 &
PID=$!
i=0
while [ $i -lt 900 ]; do grep -q "ready on" "$T/daemon.log" 2>/dev/null && break; sleep 0.1; i=$((i+1)); done
grep -q "ready on" "$T/daemon.log" || fail "the mapped daemon did not come up (port $PORT)"
kill $PID 2>/dev/null || true; wait $PID 2>/dev/null || true; PID=; rm -f .mochi/lock
[ -s .mochi/footprint/text-index ] || fail "no text index to read after the daemon run"
texts=$(wc -c < .mochi/footprint/text-index)

# 1. canonical
check canonical

# 2. corrupt: every row's OFFSET, not its id or its owner. The rows are
# (lineId, off, packed) in 8-byte cells after a 16-byte header, and `packed`
# carries the owning change; `Disk.mappedTextRd` checks the owner itself and
# falls back when it disagrees, so corrupting an id or an owner proves nothing --
# that guard catches it. A wrong `off` is the case only verifyTextBytes catches:
# the owner still agrees, and the read returns the wrong bytes from the right
# change. This is what a stamp-only check accepts whenever the stamp is
# recomputed over the corrupt bytes.
cp .mochi/footprint/text-index "$T/ti.good"
rows=$(( ($(wc -c < .mochi/footprint/text-index) - 16) / 24 ))
[ "$rows" -gt 0 ] || fail "the text index has no span rows to corrupt"
i=0
while [ $i -lt "$rows" ] && [ $i -lt 200 ]; do
  printf '\167' | dd of=.mochi/footprint/text-index bs=1 seek=$((16 + 24*i + 8)) \
    count=1 conv=notrunc status=none
  i=$((i+1))
done
if cmp -s "$T/ti.good" .mochi/footprint/text-index; then fail "the corruption did not change the file"; fi
check corrupt
# and the client must not have repaired it: writing is the daemon's side
if cmp -s "$T/ti.good" .mochi/footprint/text-index; then
  fail "the client rewrote the corrupt index; that is the daemon's to write"
fi

echo "mapped text index read by the client: ok ($texts bytes; canonical, corrupt and absent all match loaded)"
