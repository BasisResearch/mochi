#!/bin/sh
# Our own automation must not queue ahead of an agent (board SPEED): an automation
# checkout is answered off the commit lane and records no audit event, an agent's keeps
# its ticket and records one, both give the same tree, and a marked LANDING still lands.
# run_all passes the built client as $1 and the daemon as $2.
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec sh "$ROOT/tools/remote/auto_lane_test.sh" \
  "${1:-$ROOT/spec/.lake/build/bin/mochi}" "${2:-$ROOT/spec/.lake/build/bin/mochid}"
