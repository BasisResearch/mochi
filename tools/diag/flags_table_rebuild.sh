#!/bin/sh
# Re-measure the flags-table rebuild on a copy of a store (see coord/tasks/SPEED-flags-table-rebuild.json). MEM's standing note says "the table cannot be rebuilt
# on a large store: >24 GB measured", which predates 2084 (forge raws) and 2109 (the footprint
# tail), both of which changed the memory picture underneath it. Tonight's warmup rebuilt
# 2,110 landings in 14.7 s, so the note is probably stale. Measure both routes on production's
# own store, with RSS sampled from outside:
#   (a) the in-daemon warmup, which is what a fresh boot actually does
#   (b) `mochid flags-table`, the standalone writer a human would run
set -u
B=$1; SRC=$2
T=$(mktemp -d /tmp/flagsrb.XXXXXX)
echo "KEEP=$T src=$SRC"
unset MOCHI_REMOTE MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT
MOCHI_DISK_FLOOR=0; MOCHI_TOKEN=tok; export MOCHI_DISK_FLOOR MOCHI_TOKEN
echo tok > "$T/token"
cp -a "$SRC" "$T/S" || exit 2
rm -f "$T/S/.mochi/lock" "$T/S/.mochi-flags"
CHANGES=$(grep -c "" "$T/S/.mochi/log" 2>/dev/null || echo "?")
echo "--- store: $(du -sh "$T/S" | cut -f1), .mochi-flags removed"

peak_of() { # peak_of PID -> peak RSS in MB, sampled until the pid exits
  P=$1; OUT=$2
  while kill -0 "$P" 2>/dev/null; do
    awk '/^VmRSS:/{print $2}' "/proc/$P/status" 2>/dev/null >> "$OUT"
    sleep 1
  done
}

echo "=== (b) standalone: mochid flags-table"
cd "$T/S" || exit 2
: > "$T/ft.rss"
S0=$(date +%s)
"$B/mochid" flags-table > "$T/ft.log" 2>&1 &
FT=$!
peak_of "$FT" "$T/ft.rss"
wait "$FT"; rc=$?
echo "  rc=$rc in $(( $(date +%s) - S0 ))s"
echo "  peak RSS: $(sort -n "$T/ft.rss" 2>/dev/null | tail -1 | awk '{printf "%.0f MB", $1/1024}')"
echo "  table: $([ -f "$T/S/.mochi-flags" ] && stat -c '%s bytes' "$T/S/.mochi-flags" || echo 'NOT WRITTEN')"
tail -2 "$T/ft.log" 2>/dev/null | sed 's/^/  /'

echo "=== (a) in-daemon warmup, from a store with the table removed again"
rm -f "$T/S/.mochi-flags" "$T/S/.mochi/lock"
PORT=$((16000 + $$ % 900))
: > "$T/d.rss"
("$B/mochid" serve --port "$PORT" --hot --footprint --token-file "$T/token") 2>&1 \
  | stdbuf -oL awk '{printf "%d %s\n", systime(), $0; fflush()}' > "$T/d.log" &
sleep 1
DP=$(ps -eo pid,args | grep "$T/token" | grep -v grep | awk '{print $1}' | head -1)
( while kill -0 "$DP" 2>/dev/null; do awk '/^VmRSS:/{print $2}' "/proc/$DP/status" 2>/dev/null >> "$T/d.rss"; sleep 1; done ) &
SAMP=$!
i=0; while [ $i -lt 1800 ]; do grep -q "flags table: warmup gen=" "$T/d.log" 2>/dev/null && break; i=$((i+1)); sleep 1; done
sleep 2
kill $SAMP 2>/dev/null
grep -h "ready on\|flags table:" "$T/d.log" | sed 's/^[0-9]* mochid: /  /' | head -4
echo "  daemon peak RSS through boot+warmup: $(sort -n "$T/d.rss" 2>/dev/null | tail -1 | awk '{printf "%.0f MB", $1/1024}')"
echo "  table after warmup: $([ -f "$T/S/.mochi-flags" ] && stat -c '%s bytes' "$T/S/.mochi-flags" || echo 'NOT WRITTEN')"
kill "$DP" 2>/dev/null
