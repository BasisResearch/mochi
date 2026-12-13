#!/usr/bin/env bash
# C27-R-planlane: how big should --plan-pool be?
#
# Runs the same rounds at several pool sizes against a mochid on a PRODUCTION COPY
# and prints one table: round time and the whole round's cgroup peak (parent plus
# every planning child, which is what the service's MemoryMax sees).
#
# usage: poolsweep.sh BINARY SEED OUTDIR [POOLS...]        (default pools: 4 8 12 16)
#   MEMMAX=24G     MemoryMax for each round's scope
#   MIXCAP=60000   --land-hard-ms for the mixed rounds. The expensive request in
#                  `mixed9` does not finish on today's store, so it always ends at
#                  the cap; a shorter cap gives the same queueing shape in a tenth
#                  of the time. Set 600000 to use production's default.
#   ROUNDS="..."   which rounds (default: wsnew9 wsnew20 mixed9)
# Each round runs in its own cgroup so its peak is its own, not a running maximum.
set -u -o pipefail
BIN=$(readlink -f "$1"); SEED=$(readlink -f "$2"); OUT=$(readlink -m "$3"); shift 3
POOLS=${*:-4 8 12 16}
MEMMAX=${MEMMAX:-24G}
MIXCAP=${MIXCAP:-60000}
# `conflicts:pool` means "as many concurrent forking requests as the pool allows",
# which is the round that saturates the pool and so defines its memory cost
ROUNDS=${ROUNDS:-"wsnew9 wsnew20 mixed9 conflicts:pool"}
HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$OUT"
RES="$OUT/results.tsv"
printf 'round\tpool\tlands\tround_s\tmem_current_mb\ttree_rss_mb\tdaemon_peak_mb\treplanned\tstore_unchanged\n' > "$RES"

# a scope per round, so each round's memory.peak is its own
scope() { # scope UNIT -- cmd...
  local unit=$1; shift; [ "$1" = "--" ] && shift
  local user=(); [ "$(id -u)" != 0 ] && user=(--user)
  systemd-run "${user[@]}" --scope -p MemoryMax="$MEMMAX" -p MemorySwapMax=0 --quiet \
    --unit="$unit" -- "$@"
}

for round_tpl in $ROUNDS; do
  for pool in $POOLS; do
    round=${round_tpl/:pool/:$pool}
    # a 20-request round needs the admission limit raised past Limits.lands (9);
    # the 9-request rounds keep production's limit
    # the admission limit must allow the round's requests in; the 9-request
    # rounds keep production's Limits.lands of 9
    lands=9
    case "$round" in *20*) lands=24;; conflicts:*) n=${round#conflicts:}; [ "$n" -gt 9 ] && lands=$((n+4));; esac
    extra=""; case "$round" in mixed*|conflicts:*) extra="--land-hard-ms $MIXCAP";; esac
    name="pool$pool-${round//:/}"
    rm -rf "$OUT/$name"
    echo "########## $name (lands $lands${extra:+, $extra}) ##########"
    scope "c27-poolsweep-$name" -- nice -n 10 "$HERE/replay.sh" \
        "$BIN" "$SEED" "$OUT/$name" "$round" --plan-pool "$pool" --lands "$lands" $extra \
      > "$OUT/$name.log" 2>&1 || echo "  (replay exited non-zero; see $OUT/$name.log)"
    local_user=(); [ "$(id -u)" != 0 ] && local_user=(--user)
    systemctl "${local_user[@]}" stop "c27-poolsweep-$name.scope" >/dev/null 2>&1 || true
    s=$OUT/$name/summary.txt
    rs=$(awk '/^round_s /{print $2}' "$s" 2>/dev/null); rs=${rs:-?}
    mc=$(awk '/^round_mem_current_mb /{print $2}' "$s" 2>/dev/null); mc=${mc:-?}
    tr=$(awk '/^round_tree_rss_mb /{print $2}' "$s" 2>/dev/null); tr=${tr:-?}
    dp=$(grep -o 'peak_mb=[0-9]*' "$OUT/$name/journal.log" 2>/dev/null | cut -d= -f2 | sort -n | tail -1); dp=${dp:-?}
    rp=$(grep -o 'replanned=[0-9]*' "$OUT/$name/journal.log" 2>/dev/null | cut -d= -f2 | awk '{t+=$1} END{print t+0}'); rp=${rp:-?}
    su=$(awk '/^store_unchanged /{print $2}' "$s" 2>/dev/null); su=${su:-?}
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$round" "$pool" "$lands" "$rs" "$mc" "$tr" "$dp" "$rp" "$su" >> "$RES"
    tail -1 "$RES"
    sleep 3
  done
done
echo; echo "########## RESULTS ##########"; column -t "$RES" 2>/dev/null || cat "$RES"
