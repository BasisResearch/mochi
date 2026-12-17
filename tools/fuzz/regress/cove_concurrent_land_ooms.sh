#!/bin/sh
# Regression: two concurrent landings against a Cove-sized project OOM-KILL THE DAEMON.
# Both clients get exit 1 ("Empty reply from server", then connection refused), the
# service is gone, and every other agent on that project is cut off until someone
# restarts it. The store itself survives and still loads.
#
#   coveconc-1988455.scope: The kernel OOM killer killed some processes in this unit.
#   coveconc-1988455.scope: Failed with result 'oom-kill'.
#   coveconc-1988455.scope: Consumed 21.605s CPU time over 26.104s wall clock, 4G memory peak.
#
# The arithmetic, from mochid's own ready line on this store:
#   planning in children, pool 1 (sized: 24 cpus, 4096 MB from cgroup memory.max,
#   parent 711 MB, 80% of it for planning, 3222 MB per child)
# The child's budget is 80% of the WHOLE cgroup and does not subtract the parent's own
# resident footprint, which on a 123-change, 1,295-file Cove store is ~800 MB by the time
# two workspaces have been checked out. 800 + 3,222 = 4,022 MB against a 4,096 MB cap, so
# the cgroup reaches its limit and the kernel kills the daemon rather than the planner
# refusing the work.
#
# Related but distinct from the server memory cap P2 owns (the lead's 21-file Cove land
# was REFUSED at the cap; this is the daemon being killed outright).
#
# WHAT THIS MEASURES, corrected after the finding was first filed. The numbers above come
# from a daemon started WITHOUT --hot, which is the configuration production left behind
# in 1531: the launcher omitted --hot for the cove project, so lands took the
# full-history path (C27-R-cove-history-memory). tools/site/mochid/mochid-project now
# passes --hot for cove, and with it the daemon is NOT killed -- observed at 811 MB RSS,
# 983 MB peak, no oom-kill, matching P2's measured 981 MiB. So this fixture defaults to
# the production flags and passes; MOCHID_FLAGS= reproduces the pre-1531 kill. What is
# still unmeasured is whether a single land COMPLETES on this store: one ran fifteen
# minutes without finishing and without being killed, which is landing cost rather than
# this bug.
#
# Found by tools/fuzz/mochifuzz.py --cove --p2-seed <the imported Cove store>, seed
# 170001, on head 1521; reproduced standalone.
# Usage: cove_concurrent_land_ooms.sh [MOCHI] [MOCHID] [SEED_STORE]
#   SEED_STORE defaults to MOCHI_COVE_SEED, then .worker/c27-fuzz/cove/store256;
#   the test SKIPS with exit 0 when that store is absent, since it is not in the repo.
set -u
R=$(cd "$(dirname "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
SEED=${3:-${MOCHI_COVE_SEED:-$R/../../.worker/c27-fuzz/cove/store256}}
# The production launcher serves the cove project with --hot (tools/site/mochid/
# mochid-project): without it a single 21-file land already peaks at 4,046 MiB across the
# daemon group and is refused, so a run without --hot measures the pre-1531
# configuration. Default to what the box does; MOCHID_FLAGS= reproduces the old kill.
HOTFLAGS=${MOCHID_FLAGS---hot}
if [ ! -d "$SEED/.mochi" ]; then
  echo "skip: no seed store at $SEED (import Cove first; see coord/C27-R-cove-import.md)"
  exit 0
fi
T=$(mktemp -d); UNIT=coveoom-$$
cleanup() { systemctl --user stop "$UNIT.scope" 2>/dev/null; rm -rf "$T"; }
trap cleanup EXIT
cd "$T" || exit 1
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S A1 A2
cp -a --reflink=auto "$SEED/.mochi" S/.mochi || fail "copy the seed store"
rm -f S/.mochi/lock S/.mochi/remote
echo tok > token; export MOCHI_TOKEN=tok
systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 --quiet --unit="$UNIT" \
  sh -c "cd $T/S && exec $D serve --port $PORT --token-file $T/token $HOTFLAGS" > serve.log 2>&1 &
echo "daemon flags: serve --port … --token-file … ${HOTFLAGS:-(none)}"
i=0; while [ $i -lt 600 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.1; done
[ "$(curl -s -o /dev/null -w '%{http_code}' "$URL/api")" = 200 ] || fail "the daemon never became ready"

(cd A1 && $M workspace new a1 --base head --remote $URL >/dev/null 2>&1) || fail "ws a1"
(cd A2 && $M workspace new a2 --base head --remote $URL >/dev/null 2>&1) || fail "ws a2"
printf '\n# edit by a1\n' >> A1/ws/a1/build-terminfo
printf '\n# edit by a2\n' >> A2/ws/a2/kitty/main.py

# The property is that the DAEMON SURVIVES two concurrent landings, not that they
# finish: with --hot a land on a 1,295-file workspace can run for many minutes (its own
# question, C27-R-cove-history-memory), and a gate must not wait for it. Each client is
# bounded; whatever they return, the daemon is then asked whether it is still serving.
LAND_WAIT=${LAND_WAIT:-240}
(cd A1 && timeout "$LAND_WAIT" $M land --agent a1 --intent "concurrent a1" a1 --remote $URL > "$T/l1.out" 2>&1) & L1=$!
(cd A2 && timeout "$LAND_WAIT" $M land --agent a2 --intent "concurrent a2" a2 --remote $URL > "$T/l2.out" 2>&1) & L2=$!
# Wait for the clients, not the intentionally long-lived background service.
wait "$L1" || :
wait "$L2" || :
echo "a1: $(head -1 "$T/l1.out")"
echo "a2: $(head -1 "$T/l2.out")"
code=$(curl -s -o /dev/null -w '%{http_code}' --max-time 20 "$URL/api" 2>/dev/null)
echo "daemon after the two landings: api=$code"
(cd S && rm -f .mochi/lock && $M log -n 1 >/dev/null 2>&1) && echo "the store still loads" \
  || echo "AND THE STORE NO LONGER LOADS"

if [ "$code" = 200 ]; then
  echo "ok: the daemon survived two concurrent landings"
  exit 0
fi
echo "REPRODUCED: two concurrent landings killed the daemon (api=$code); it is no longer serving"
exit 1
