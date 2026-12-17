#!/bin/sh
# The gate for C27-R-daemon-crash-flake's cause: a suite whose port is already taken must
# SAY SO, not fail later as something else.
#
# What the flake was. The suites took their port from `$$ % 20000`, and retry_test's
# second daemon from `PORT + 1`. When anything else already held that number the daemon
# failed to bind, the suite's readiness wait (`for i in $(seq 50) ... break`) fell through
# WITHOUT CHECKING, and the client then talked to whatever else was listening. The run
# died two lines later at `p4proof C2/ws/q/D.lean`, because `workspace new q --base 1` had
# succeeded against a FOREIGN store that has no D.lean:
#
#   FileNotFoundError: [Errno 2] No such file or directory: 'C2/ws/q/D.lean'
#
# which is the failure reported on the board, reproduced here on demand. The original
# report's one-line evidence -- the daemon's own `mochid: objects: mapped (0 MB)` -- is
# what the readiness timeout's log tail ends with, which is why it looked like a daemon
# startup problem rather than a port problem.
#
# This test pins retry_test's ports, occupies the second one with a daemon serving a
# different store, and requires the suite to fail with a message that NAMES the port or
# the store mismatch. A FileNotFoundError, or any failure that does not name it, is a
# regression of the fix.
# Usage: tools/remote/port_collision_test.sh   (after `lake build mochi mochid`; needs python3)
set -e
command -v python3 >/dev/null 2>&1 || { echo "FAIL: python3 is not on PATH, and this suite needs it (see C27-R-daemon-crash-flake); a suite that cannot run has NOT passed" >&2; exit 1; }
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi; D=$B/mochid
T=$(mktemp -d); FQ=
cleanup() { [ -n "$FQ" ] && kill "$FQ" 2>/dev/null; rm -rf "$T"; }
trap cleanup EXIT
cd "$T" || exit 1
fail() { echo "FAIL: $1"; exit 1; }

# a foreign store: one change, no D.lean, like anything else that might hold the port
mkdir -p F/src
printf 'print(1)\n' > F/src/main.py
(cd F && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "foreign store"

FIX=$(python3 "$R/tools/remote/free_port.py" 2 | head -1)
TAKEN=$((FIX + 1))
python3 - "$R" "$FIX" "$TAKEN" <<'MK' || fail "could not pin the suite's ports"
import sys, pathlib
root, fix, taken = sys.argv[1], sys.argv[2], sys.argv[3]
src = pathlib.Path(root + "/tools/remote/retry_test.sh").read_text()
a = 'PORT=$(python3 "$R/tools/remote/free_port.py" 2 | head -1)'
b = 'PORT2=$(python3 "$R/tools/remote/free_port.py" 2 | tail -1)'
if a not in src or b not in src:
    raise SystemExit("retry_test.sh no longer picks two free ports the way this test pins them")
src = src.replace(a, "PORT=" + fix).replace(b, "PORT2=" + taken)
src = src.replace('R=$(cd "$(dirname "$0")/../.." && pwd)', "R=" + root)
pathlib.Path("suite.sh").write_text(src)
MK

(cd F && exec "$D" serve --port "$TAKEN") > foreign.log 2>&1 & FQ=$!
i=0; while [ $i -lt 300 ]; do curl -s -o /dev/null "http://127.0.0.1:$TAKEN/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done
[ "$(curl -s -o /dev/null -w '%{http_code}' "http://127.0.0.1:$TAKEN/api")" = 200 ] ||
  fail "the foreign daemon did not start, so this test would prove nothing"

set +e
DAEMON=1 timeout 1200 sh suite.sh > suite.out 2>&1
rc=$?
set -e
[ "$rc" = 0 ] && fail "the suite passed with its port taken by another store, which it cannot have tested honestly"
grep -q 'FileNotFoundError' suite.out &&
  fail "the suite still dies as a missing file instead of naming the port: $(grep -m1 FileNotFoundError suite.out)"
if grep -qE 'another process holds that port|did not report ready on' suite.out; then
  echo "port collision: named it ($(grep -m1 -oE 'FAIL: [^:]*' suite.out))"
  echo PASS
  exit 0
fi
fail "the suite failed, but not with a message naming the port or the store mismatch: $(grep -m1 '^FAIL' suite.out | head -c 200)"
