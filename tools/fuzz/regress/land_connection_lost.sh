#!/bin/sh
# C31-R-client-hang: a land whose server takes the request and then stops answering must
# FAIL with a message telling the agent to check `mochi log`, not hang. Before the fix
# `httpPost` gave curl no deadline at all, so a deploy restarting mochid mid-landing left
# `mochi land` blocked on a futex with curl still running -- measured at 2 h 23 min, three
# agents about two hours each. The wording it needs already existed in `unreachableHint`;
# the client never reached it. Drives both shapes: a reset connection and a silent server.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi} D=${2:-$B/mochid}
exec python3 -B -u "$R/tools/remote/land_connection_lost_test.py" --mochi "$M" --mochid "$D"
