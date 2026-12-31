#!/bin/sh
# SPEED/fast-lane: a request whose plan is known to be cheap gets a reserved planning slot.
#
# In production's hour to 2026-12-24, agent:workspace-rm waited 1,224 s and 861 s IN THE
# QUEUE for plans of 0.43 s and 0.48 s, behind land and resolve plans of 400-580 s in the
# three-slot pool. `cheapReserve` holds one slot back: an ordinary plan may take at most
# `pool - cheapReserve`, so a cheap request waits at most for another cheap one.
#
# THIS ASSERTS THE DAEMON'S OWN DECISION, not a clock. A timing differential cannot show
# the property on a test store, because nothing there is expensive enough to hold a slot:
# measured here, a land of 200 changed files is refused as stale in 0.17 s and a
# `workspace new --base 1` is answered from the head texts in 0.28 s. The same mistake was
# made and corrected on the automation lane, whose gate asserts `lane=read auto=1`. The
# pool ARITHMETIC is pinned by #guards on poolCapFor in Mochid.lean; this pins the
# CLASSIFICATION -- which request is given the reservation.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); SPID=
cleanup() { if [ -n "$SPID" ]; then kill "$SPID" 2>/dev/null || :; fi; rm -rf "$T"; }
trap cleanup EXIT
fail() {
  echo "FAIL: $*"
  # the journal is the evidence this gate reads; show it rather than leaving a bare
  # "took the '' ceiling", which says nothing about why the field was not found
  echo "--- attempt lines in the daemon journal ---"
  grep "attempt kind=" "$T/serve.log" 2>/dev/null | tail -5 || echo "(none)"
  echo "--- kinds seen ---"
  grep -o "attempt kind=[^ ]*" "$T/serve.log" 2>/dev/null | sort -u || echo "(none)"
  exit 1
}
ok() { printf '  ok   %s\n' "$1"; }
export MOCHI_DISK_FLOOR=0 MOCHI_TOKEN=tok MOCHI_CACHE="$T/cache"
unset MOCHI_REMOTE MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT MOCHI_AUTOMATION

mkdir -p "$T/store" "$T/src" "$T/a"
printf 'base\n' > "$T/src/a.txt"
printf 'tok\n' > "$T/token"
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$M" --mochid "$D" \
  --store "$T/store" --source "$T/src" --env "$T/genesis.env" >/dev/null || exit 1
. "$T/genesis.env"
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
(cd "$T/store" && exec "$D" serve --port "$PORT" --token-file "$T/token" --plan-pool 3) > "$T/serve.log" 2>&1 & SPID=$!
i=0
until curl -fsS -o /dev/null "$URL/api" 2>/dev/null; do
  i=$((i+1)); [ "$i" -lt 400 ] || { cat "$T/serve.log"; fail "daemon did not start"; }; sleep 0.05
done

pool_of() {  # pool_of KIND -> the pool ceiling the daemon recorded for that request kind
  grep "attempt kind=$1 " "$T/serve.log" | tail -1 | sed -n 's/.* pool=\([a-z]*\) .*/\1/p'
}

# 1. workspace-rm is CHEAP: 0.43 s plans must not queue behind 580 s ones
(cd "$T/a" && "$M" workspace new victim --base 1 --remote "$URL" >/dev/null) || fail "setup checkout"
(cd "$T/a" && "$M" workspace rm victim --discard-unlanded --remote "$URL" >/dev/null) || fail "workspace rm"
got=$(pool_of agent:workspace-rm)
[ "$got" = cheap ] || fail "workspace-rm took the '$got' ceiling, not the reserved cheap one"
ok "a workspace-rm is admitted on the reserved cheap ceiling"

# 2. an ordinary plan is NOT: it may hold at most pool - cheapReserve
(cd "$T/a" && "$M" workspace new lander --base 1 --remote "$URL" >/dev/null) || fail "setup checkout"
printf 'edited\n' > "$T/a/ws/lander/a.txt"
(cd "$T/a" && "$M" land --agent t --intent "an ordinary plan" lander --remote "$URL" >/dev/null) || fail land
got=$(pool_of agent:land)
[ "$got" = agent ] || fail "a land took the '$got' ceiling, so it could hold the reserved slot"
ok "a land is held to the ordinary ceiling, so it cannot take the reserved slot"

# 3. one of OUR OWN jobs stays capped, however cheap its command is (SPEED/H29): a
#    cheap-looking automation request must not be promoted into the reservation
(cd "$T/a" && "$M" workspace new autovictim --base 1 --remote "$URL" >/dev/null) || fail "setup checkout"
(cd "$T/a" && MOCHI_AUTOMATION=1 "$M" workspace rm autovictim --discard-unlanded --remote "$URL" >/dev/null) || fail "automation rm"
got=$(pool_of agent:workspace-rm)
[ "$got" = auto ] || fail "an automation workspace-rm took '$got', not the automation ceiling"
ok "an automation request keeps the automation ceiling even when its command is cheap"

echo "cheap_lane_test: ok"
