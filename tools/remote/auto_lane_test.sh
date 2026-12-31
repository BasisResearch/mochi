#!/bin/sh
# Our own automation must not queue ahead of an agent (board SPEED).
#
#   sh tools/remote/auto_lane_test.sh [PATH-TO-mochi] [PATH-TO-mochid]
#
# Three properties, each checked against a real daemon rather than argued:
#   1. an automation checkout records NO workspace_new audit event -- it was answered off
#      the commit lane;
#   2. an agent checkout still records one -- it kept its ticket, unchanged;
#   3. the two produce the SAME tree, so the lane costs the caller nothing.
# Plus the fail-closed case: a marked request that is not a checkout is not given the
# lane, and a marked LANDING still lands.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
CLI=${1:-spec/.lake/build/bin/mochi}
BIN=${2:-spec/.lake/build/bin/mochid}
for f in "$CLI" "$BIN"; do [ -x "$f" ] || { echo "auto_lane_test: no binary at $f" >&2; exit 2; }; done
case "$CLI" in /*) ;; *) CLI=$PWD/$CLI ;; esac
case "$BIN" in /*) ;; *) BIN=$PWD/$BIN ;; esac

T=$(mktemp -d "${TMPDIR:-/tmp}/auto_lane.XXXXXX")
PORT=${MOCHI_TEST_PORT_AUTO:-39931}
pids=""
cleanup() { for p in $pids; do kill "$p" 2>/dev/null || true; done; rm -rf "$T"; }
trap cleanup EXIT INT TERM
fail=0
check() { if [ "$2" = "$3" ]; then printf '  ok   %-42s %s\n' "$1" "$2"
          else printf '  FAIL %-42s got %s want %s\n' "$1" "$2" "$3"; fail=1; fi; }

# A store with one change to check out.
mkdir -p "$T/src/sub"; printf 'hello\n' > "$T/src/a.txt"; printf 'x\n' > "$T/src/sub/b.txt"
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$CLI" --mochid "$BIN" \
  --store "$T/store" --source "$T/src" --env "$T/genesis.env" >/dev/null || exit 1
. "$T/genesis.env"
printf 'auto-lane-token' > "$T/token"

( cd "$T/store" && exec "$BIN" serve --port "$PORT" --token-file "$T/token" ) > "$T/d.log" 2>&1 &
pids="$pids $!"
n=0; while [ $n -lt 800 ]; do grep -q "^mochid: ready on" "$T/d.log" 2>/dev/null && break; n=$((n+1)); sleep 0.25; done
grep -q "^mochid: ready on" "$T/d.log" || { echo "auto_lane_test: daemon did not come up" >&2; tail -5 "$T/d.log" >&2; exit 1; }

# The marker this case is ABOUT must not arrive from the caller: mochi-suite-check sets
# MOCHI_AUTOMATION=1 for its own checkout, and with it inherited both checkouts here are
# automation, so neither records an audit event and both take the read lane -- which is
# how this gate read as failing on the box for every revision from 2130 to 2136.
unset MOCHI_AUTOMATION
export MOCHI_TOKEN=auto-lane-token
URL="http://127.0.0.1:$PORT"
mkdir -p "$T/w"; cd "$T/w"
"$CLI" workspace new byagent --base 1 --remote "$URL" >/dev/null 2>&1 ||
  { echo "  FAIL the agent checkout failed"; fail=1; }
MOCHI_AUTOMATION=1 "$CLI" workspace new byauto --base 1 --remote "$URL" >/dev/null 2>&1 ||
  { echo "  FAIL the automation checkout failed"; fail=1; }

EV="$T/store/.mochi/events.jsonl"
check "the agent's checkout is in the audit log" \
  "$(grep -c '"workspace":"byagent"' "$EV" 2>/dev/null)" 1
check "the automation checkout is NOT" \
  "$(grep -c '"workspace":"byauto"' "$EV" 2>/dev/null)" 0
# the marker reached the daemon at all, so a silent no-op cannot pass as success
# Assert the LANE DECISION, not merely that the marker arrived: the read lane replaces
# `path=` in the journal with its phase, so this is the line that says what was done.
check "the automation checkout took the read lane" \
  "$(grep -c 'lane=read auto=1 event=dropped' "$T/d.log" 2>/dev/null)" 1
check "the agent's checkout did NOT take it" \
  "$(grep -c 'ws=byagent.*lane=read' "$T/d.log" 2>/dev/null)" 0

# Same tree either way: the lane must cost the caller nothing.
if diff -r -q "$T/w/ws/byagent" "$T/w/ws/byauto" -x .mochi >/dev/null 2>&1; then
  printf '  ok   %-42s identical\n' "both checkouts give the same tree"
else
  echo "  FAIL the two checkouts differ"; diff -r -q "$T/w/ws/byagent" "$T/w/ws/byauto" -x .mochi | head -5; fail=1
fi

# FAIL CLOSED: a marked LANDING is a plan with a batch, so the lane must hand it back to
# the commit order and it must still land. This is the check that a marker cannot be used
# to skip a write.
printf 'edited\n' >> "$T/w/ws/byagent/a.txt"
if ( cd "$T/w" && MOCHI_AUTOMATION=1 "$CLI" land --agent lane --intent "a marked landing still lands" byagent --remote "$URL" ) > "$T/land.out" 2>&1; then
  check "a marked landing still lands" "$(grep -c 'landed' "$T/land.out")" 1
else
  echo "  FAIL a marked landing was refused:"; sed 's/^/    /' "$T/land.out"; fail=1
fi
check "and it is in the log as a change" \
  "$(cd "$T/store" && "$CLI" log 2>/dev/null | grep -c 'a marked landing still lands')" 1

[ $fail -eq 0 ] && echo "auto_lane_test: ok" || echo "auto_lane_test: FAILED"
exit $fail
