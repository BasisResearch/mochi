#!/usr/bin/env bash
# Run N concurrent `opencode run` sessions on the textstats task against the local llama-server.
# usage: bench-opencode.sh N [outdir]   (run on the box; template in /opt/bench/template)
set -u
N=$1; OUT=${2:-/opt/bench/results/n$N}
PROMPT="Implement word_freq and top_k in textstats.py so that python3 -m pytest -q passes. Run the tests to confirm."
rm -rf "$OUT"; mkdir -p "$OUT"
curl -s 127.0.0.1:8080/metrics > "$OUT/metrics.before"
date -u +%Y-%m-%dT%H:%M:%SZ > "$OUT/start"; T0=$(date +%s.%N)
for i in $(seq 1 "$N"); do
  W=/opt/bench/work/n$N-$i; rm -rf "$W"; cp -r /opt/bench/template "$W"
  ( cd "$W"; s=$(date +%s.%N)
    timeout 3600 opencode run --auto --format json --title "bench-n$N-$i" "$PROMPT" > "$OUT/s$i.jsonl" 2> "$OUT/s$i.err"
    rc=$?; e=$(date +%s.%N)
    if python3 -m pytest -q >/dev/null 2>&1; then ok=pass; else ok=fail; fi
    echo "$i $rc $ok $s $e" > "$OUT/s$i.done" ) &
done
wait
T1=$(date +%s.%N); echo "$T0 $T1" > "$OUT/wall"
date -u +%Y-%m-%dT%H:%M:%SZ > "$OUT/end"
curl -s 127.0.0.1:8080/metrics > "$OUT/metrics.after"
# epoch bounds: --since with a bare date string is read in the box's local timezone
journalctl -u llama-server --no-pager --since "@${T0%.*}" --until "@$(( ${T1%.*} + 1 ))" > "$OUT/server.log"
