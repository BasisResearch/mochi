#!/bin/sh
# Do concurrent `mochi` processes on one store keep every acknowledged change?
# Usage: concurrent_store_check.sh MOCHI DIR [WRITERS] [ROUNDS]   (DIR on ext4)
# Each round, WRITERS processes run `mochi snapshot` on one store at the same instant. Checks: the
# number of changes in `mochi log` equals the number of snapshots that exited 0, and the store reads.
# On 9407de1 (no locking in the shell) this fails: see docs/linux.md.
set -u
M=$1; DIR=$2; W=${3:-8}; ROUNDS=${4:-20}
R="$DIR/concurrent-store"; rm -rf "$R"; mkdir -p "$R"; cd "$R"; "$M" init >/dev/null
for i in $(seq 1 "$W"); do mkdir "w$i"; echo "file $i" > "w$i/f$i.txt"; done
ok=0
for round in $(seq 1 "$ROUNDS"); do
  for i in $(seq 1 "$W"); do echo "r$round" >> "w$i/f$i.txt"; ("$M" snapshot "w$i" >/dev/null 2>&1; echo $? > "rc.$i") & done
  wait
  for i in $(seq 1 "$W"); do [ "$(cat rc.$i)" = 0 ] && ok=$((ok + 1)); done
done
inlog=$("$M" log 2>log.err | grep -c '^change')
echo "concurrent_store_check: $ok snapshots acknowledged, $inlog changes readable in the log$( [ -s log.err ] && printf '; mochi log: %s' "$(head -c 200 log.err)")"
[ "$inlog" = "$ok" ] && [ ! -s log.err ]
