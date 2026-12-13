#!/usr/bin/env bash
# C27-R-planlane: replay 9 concurrent agent requests against a mochid running on a
# PRODUCTION COPY. Never production: the daemon is started in OUTDIR, on a loopback
# port, with no token. Records each request's client wall time and the daemon's own
# journal line, then checks the store bytes did not change.
#
# usage: replay.sh BINARY SEED OUTDIR MIX [EXTRA_MOCHID_ARGS...]
#   MIX: wsnew9  = nine copies of the captured official workspace-new request
#        mixed9  = one expensive `conflicts` then eight workspace-new
set -u -o pipefail
BIN=$(readlink -f "$1"); SEED=$(readlink -f "$2"); OUT=$(readlink -m "$3"); MIX=$4; shift 4
PORT=${PORT:-7999}
CLI=${CLI:-mochi}
HEXFILE=${HEXFILE:-$(dirname "$0")/../concurrency-bench/request.hex}
[ -e "$OUT" ] && { echo "replay: $OUT exists; use a new directory" >&2; exit 2; }
mkdir -p "$OUT/.mochi"
cp --reflink=auto "$SEED/.mochi/objects" "$SEED/.mochi/log" "$OUT/.mochi/"
before_o=$(sha256sum < "$OUT/.mochi/objects" | cut -d' ' -f1)
before_l=$(sha256sum < "$OUT/.mochi/log" | cut -d' ' -f1)
cd "$OUT"

echo "== flags-table ==" >> "$OUT/run.log"
{ time "$BIN" flags-table ; } >> "$OUT/run.log" 2>&1 \
  || { echo "replay: flags-table failed" >&2; tail -5 "$OUT/run.log" >&2; exit 1; }

# flags-table has exited; start the round's peak from here so the number is
# the daemon plus its planning children, not the one-off table build
CG0=$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup 2>/dev/null)
echo 0 > "/sys/fs/cgroup${CG0}/memory.peak" 2>/dev/null || true
"$BIN" serve --port "$PORT" --hot "$@" > "$OUT/daemon.out" 2> "$OUT/journal.log" &
DPID=$!
trap 'kill -TERM $DPID 2>/dev/null' EXIT
for _ in $(seq 1 900); do
  grep -q "^mochid: ready" "$OUT/journal.log" 2>/dev/null && break
  kill -0 $DPID 2>/dev/null || { echo "replay: daemon died at boot" >&2; tail -20 "$OUT/journal.log" >&2; exit 1; }
  sleep 1
done
grep -q "^mochid: ready" "$OUT/journal.log" || { echo "replay: daemon not ready" >&2; tail -20 "$OUT/journal.log" >&2; exit 1; }
grep -m1 "^mochid: ready" "$OUT/journal.log" >> "$OUT/run.log"

xxd -r -p < "$HEXFILE" > "$OUT/wsnew.bin"

fire_wsnew() { local i=$1 t0 t1 code
  t0=$(date +%s.%N)
  code=$(curl -s -o "$OUT/reply-$i.bin" -w '%{http_code}' --max-time 3600 \
    --data-binary "@$OUT/wsnew.bin" "http://127.0.0.1:$PORT/api/v1" 2>"$OUT/curl-$i.err") || code=000
  t1=$(date +%s.%N)
  printf '%s workspace-new %s %s\n' "$i" "$code" \
    "$(awk -v a="$t0" -v b="$t1" 'BEGIN{printf "%.3f", b-a}')" >> "$OUT/client.log"
}
fire_conflicts() { local i=$1 t0 t1 code
  t0=$(date +%s.%N)
  if "$CLI" conflicts --remote "http://127.0.0.1:$PORT" > "$OUT/reply-$i.txt" 2>&1; then code=ok; else code=ERR; fi
  t1=$(date +%s.%N)
  printf '%s conflicts %s %s\n' "$i" "$code" \
    "$(awk -v a="$t0" -v b="$t1" 'BEGIN{printf "%.3f", b-a}')" >> "$OUT/client.log"
}

# Sample the round's real footprint while it runs: the cgroup's memory.current
# (shared pages counted once, which is what MemoryMax enforces) and the summed
# RSS of the daemon and its planning children (an upper bound that double-counts
# what a fork shares). No reset needed: this only looks at the round itself.
CGD=$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup 2>/dev/null)
( maxcur=0; maxrss=0
  while kill -0 $DPID 2>/dev/null; do
    cur=$(cat "/sys/fs/cgroup${CGD}/memory.current" 2>/dev/null || echo 0)
    [ "$cur" -gt "$maxcur" ] 2>/dev/null && maxcur=$cur
    rss=$(( $(awk '{print $24}' /proc/$DPID/stat 2>/dev/null || echo 0) ))
    for t in /proc/$DPID/task/*/children; do
      [ -r "$t" ] || continue
      for cp in $(cat "$t" 2>/dev/null); do
        case "$cp" in ''|*[!0-9]*) continue;; esac
        rss=$(( rss + $(awk '{print $24}' /proc/$cp/stat 2>/dev/null || echo 0) ))
      done
    done
    [ "$rss" -gt "$maxrss" ] 2>/dev/null && maxrss=$rss
    echo "$maxcur $maxrss" > "$OUT/.mem"
    sleep 0.1
  done ) &
MEMSAMP=$!
START=$(date +%s.%N)
PIDS=()
case "$MIX" in
  wsnew9) for i in $(seq 0 8); do fire_wsnew "$i" & PIDS+=($!); done ;;
  mixed9) fire_conflicts 0 & PIDS+=($!); sleep 0.3; for i in $(seq 1 8); do fire_wsnew "$i" & PIDS+=($!); done ;;
  mixed9last) for i in $(seq 1 8); do fire_wsnew "$i" & PIDS+=($!); done; sleep 0.3; fire_conflicts 0 & PIDS+=($!) ;;
  wsnew20) for i in $(seq 0 19); do fire_wsnew "$i" & PIDS+=($!); done ;;
  conflicts:*) # N concurrent `conflicts`, the cheapest request that actually
    # forks a planner child, so this is the round that shows what a pool of
    # P costs in memory: P children planning at once
    for i in $(seq 1 "${MIX#conflicts:}"); do fire_conflicts "$i" & PIDS+=($!); done ;;
  *) echo "replay: unknown mix $MIX" >&2; exit 2 ;;
esac
wait "${PIDS[@]}"
END=$(date +%s.%N)
ROUND=$(awk -v a="$START" -v b="$END" 'BEGIN{printf "%.3f", b-a}')
# the whole round's footprint, parent plus every planning child, as the
# service's MemoryMax sees it (cgroup v2 memory.peak; - when not in one)
CG=$(awk -F: '$1=="0"{print $3}' /proc/self/cgroup 2>/dev/null)
CGPEAK=$(awk '{printf "%d", $1/1048576}' "/sys/fs/cgroup${CG}/memory.peak" 2>/dev/null || echo -)
read MAXCUR MAXRSS < "$OUT/.mem" 2>/dev/null || { MAXCUR=0; MAXRSS=0; }
kill -KILL $MEMSAMP 2>/dev/null || true
[ -n "$CGPEAK" ] || CGPEAK=-

sleep 2
kill -KILL $DPID 2>/dev/null || true
kill -TERM $DPID 2>/dev/null; wait $DPID 2>/dev/null
trap - EXIT
after_o=$(sha256sum < "$OUT/.mochi/objects" | cut -d' ' -f1)
after_l=$(sha256sum < "$OUT/.mochi/log" | cut -d' ' -f1)
{
  echo "mix $MIX"
  echo "round_s $ROUND"
  echo "round_mem_current_mb $(( MAXCUR / 1048576 ))"
  echo "round_tree_rss_mb $(( MAXRSS * 4096 / 1048576 ))"
  echo "cgroup_peak_mb $CGPEAK"
  echo "store_unchanged $([ "$before_o" = "$after_o" ] && [ "$before_l" = "$after_l" ] && echo yes || echo NO)"
  echo "objects_sha256 $after_o"
  echo "log_sha256 $after_l"
  echo "== client: idx kind status wall_s =="; sort -n "$OUT/client.log"
  echo "== replies: file bytes sha256 =="
  for f in "$OUT"/reply-*; do printf '%s %s %s\n' "$(basename "$f")" "$(stat -c%s "$f")" "$(sha256sum < "$f" | cut -d' ' -f1)"; done
  echo "== journal =="; grep '^mochid: request ' "$OUT/journal.log" || true
} > "$OUT/summary.txt"
cat "$OUT/summary.txt"
