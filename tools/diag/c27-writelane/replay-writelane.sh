#!/usr/bin/env bash
# C27-R-writelane: three `workspace new` behind one slow `refresh`, against a mochid
# running on a PRODUCTION COPY. Never production: the daemon is started in OUTDIR, on
# a loopback port, with no token, and the store bytes are hashed before and after.
#
# The head of the queue is a real `mochi refresh` of a workspace with an edit: it
# takes the commit lane and it is slow on a store this size, which is the
# head-of-line condition. Behind it go three copies of the captured official
# `workspace new` request, HEAD_START seconds later: the client does read round
# trips before its POST, so 0.3 s does not put the refresh at the head. The journal
# order is checked at the end. HEAD_BASE is how far behind the landing
# workspace is, which is what makes the refresh slow.
# Pass --land-hard-ms 60000 so the round costs
# a minute instead of twenty; the queue effect does not depend on the cap's value.
#
# usage: replay-writelane.sh BINARY CLIENT SEED OUTDIR [EXTRA_MOCHID_ARGS...]
#   BINARY  mochid to run        CLIENT  mochi to drive the refresh
#   SEED    a production copy (holds .mochi/objects and .mochi/log)
set -u -o pipefail
BIN=$(readlink -f "$1"); CLI=$(readlink -f "$2"); SEED=$(readlink -f "$3"); OUT=$(readlink -m "$4"); shift 4
PORT=${PORT:-$(( 20000 + RANDOM % 20000 ))}
HEXFILE=${HEXFILE:-$(dirname "$0")/../concurrency-bench/request.hex}
[ -e "$OUT" ] && { echo "replay-writelane: $OUT exists; use a new directory" >&2; exit 2; }
mkdir -p "$OUT/.mochi" "$OUT/client"
cp --reflink=auto "$SEED/.mochi/objects" "$SEED/.mochi/log" "$OUT/.mochi/"
before_o=$(sha256sum < "$OUT/.mochi/objects" | cut -d' ' -f1)
before_l=$(sha256sum < "$OUT/.mochi/log" | cut -d' ' -f1)
cd "$OUT"

echo "== flags-table ==" >> "$OUT/run.log"
{ time "$BIN" flags-table ; } >> "$OUT/run.log" 2>&1 \
  || { echo "replay-writelane: flags-table failed" >&2; tail -5 "$OUT/run.log" >&2; exit 1; }

"$BIN" serve --port "$PORT" --hot "$@" > "$OUT/daemon.out" 2> "$OUT/journal.log" &
DPID=$!
trap 'kill -TERM $DPID 2>/dev/null' EXIT
for _ in $(seq 1 900); do
  grep -q "^mochid: ready" "$OUT/journal.log" 2>/dev/null && break
  kill -0 $DPID 2>/dev/null || { echo "replay-writelane: daemon died at boot" >&2; tail -20 "$OUT/journal.log" >&2; exit 1; }
  sleep 1
done
grep -q "^mochid: ready" "$OUT/journal.log" || { echo "replay-writelane: daemon not ready" >&2; tail -20 "$OUT/journal.log" >&2; exit 1; }
grep -m1 "^mochid: ready" "$OUT/journal.log" >> "$OUT/run.log"
URL="http://127.0.0.1:$PORT"

# The workspace the refresh will be about, and one edit in it, made before the round
# so the round itself is only the refresh and the three workspace-news.
echo "== prepare the refresh's workspace ==" >> "$OUT/run.log"
( cd "$OUT/client" && "$CLI" workspace new wl-head --base "${HEAD_BASE:-100}" --remote "$URL" ) >> "$OUT/run.log" 2>&1 \
  || { echo "replay-writelane: could not make the refresh's workspace" >&2; tail -5 "$OUT/run.log" >&2; exit 1; }
printf '\n-- C27-R-writelane fixture edit\n' >> "$OUT/client/ws/wl-head/README.md"

xxd -r -p < "$HEXFILE" > "$OUT/wsnew.bin"

fire_wsnew() { local i=$1 t0 t1 code
  t0=$(date +%s.%N)
  code=$(curl -s -o "$OUT/reply-$i.bin" -w '%{http_code}' --max-time 3600 \
    --data-binary "@$OUT/wsnew.bin" "$URL/api/v1" 2>"$OUT/curl-$i.err") || code=000
  t1=$(date +%s.%N)
  printf '%s workspace-new %s %s\n' "$i" "$code" \
    "$(awk -v a="$t0" -v b="$t1" 'BEGIN{printf "%.3f", b-a}')" >> "$OUT/client.log"
}
# The slow head. On a clone of Mochi's own store every other lane request plans in
# single-digit seconds — a `refresh` in about 3 s, a `land` in about 4 s — so neither
# can hold the queue. A `resolve` is the one that is genuinely slow here (board note
# 660: about 6 min of CPU each), which is the head-of-line condition this item is
# about. HEAD_RESOLVE picks which landing's flag it names; the resolve is expected to
# be refused (it does not name every conflict of its base), and that is fine: the
# lane waits on its *plan*, which is what blocks.
fire_head() { local t0 t1 code
  t0=$(date +%s.%N)
  if ( cd "$OUT/client" && "$CLI" resolve "${HEAD_RESOLVE:-L18}" --workspace wl-head \
        --intent "C27-R-writelane fixture: a slow head" --remote "$URL" ) \
        > "$OUT/reply-head.txt" 2>&1
    then code=ok; else code=ERR; fi
  t1=$(date +%s.%N)
  printf 'H resolve %s %s\n' "$code" \
    "$(awk -v a="$t0" -v b="$t1" 'BEGIN{printf "%.3f", b-a}')" >> "$OUT/client.log"
}

PIDS=()
fire_head & PIDS+=($!)
# Wait until the daemon has actually admitted the head and started planning it. The
# client does several read round trips before its POST, so a fixed sleep cannot put
# the head in front; the journal can. (`attempt` is logged when planning begins.)
for _ in $(seq 1 600); do
  grep -q "attempt kind=agent:resolve" "$OUT/journal.log" 2>/dev/null && break
  sleep 0.25
done
grep -q "attempt kind=agent:resolve" "$OUT/journal.log" \
  || { echo "replay-writelane: the head never started planning" >&2; exit 1; }
for i in 1 2 3; do fire_wsnew "$i" & PIDS+=($!); done
for pid in "${PIDS[@]}"; do wait "$pid" || true; done

after_o=$(sha256sum < "$OUT/.mochi/objects" | cut -d' ' -f1)
after_l=$(sha256sum < "$OUT/.mochi/log" | cut -d' ' -f1)
{
  # The head land may succeed; the point of the fixture is the three workspace-news
  # behind it, and those are batchless, so what must hold is that they append nothing.
  echo "head_changed_store $([ "$before_o" = "$after_o" ] && [ "$before_l" = "$after_l" ] && echo no || echo yes)"
  echo "workspace_new_batches $(grep -cE 'request id=[0-9]+ kind=agent:workspace-new.*cand=ws' "$OUT/journal.log") of 3 answered from the batchless ws path"
  echo "objects_before $before_o"
  echo "objects_after  $after_o"
} >> "$OUT/summary.txt"
echo "== client =="; sort "$OUT/client.log"
echo "== journal =="; grep -E '^mochid: (attempt|request|a request)' "$OUT/journal.log" || true
echo "== store =="; cat "$OUT/summary.txt"
second=$(grep -oE '^mochid: request id=[0-9]+ kind=agent:[a-z-]+' "$OUT/journal.log" | sed -n '2p' | grep -oE 'agent:[a-z-]+')
echo "== order == the round's first request after the setup workspace new: ${second:-none}"
[ "$second" = "agent:resolve" ] || echo "WARNING: the resolve was not at the head of the round; raise HEAD_START"
