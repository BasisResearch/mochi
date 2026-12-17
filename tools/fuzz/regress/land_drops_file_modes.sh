#!/bin/sh
# Regression: `mochi land` does not capture file modes. An agent who sets the executable
# bit on a script in its workspace, or makes a symlink, and lands it, loses both
# silently: the reply is "flags: clean", and a fresh checkout of the landed change has
# mode 644, a plain file where the symlink was, and an EMPTY ws/NAME/.mochi/modes.
#
#   before land:     s.sh=755   link -> a.txt
#   land exit=0      change 2 submitted / change 2 landed
#   fresh checkout:  s.sh=644   link = <not a symlink>   .mochi/modes = []
#
# C27-R-modes (1591) gave Mochi modes on the tree's create op, a mode-change op,
# modeConflict, the checkout writing .mochi/modes for the shell to apply, and mogi
# import/export reading and writing git's modes. Every one of those paths works -- but
# they are all reachable only from GIT: tools/modes_mirror_test.sh drives each case with
# `mogi import --mochi`, and its step 3 comment "chmod -x, landed" means git committed
# the change and the IMPORT landed it, not that a client did. Nothing in the shell reads
# a mode off a workspace's disk, so `mochi land` cannot express one.
#
# Why it matters now: Cove's 68 executables and its symlink are correct in the store
# because they came from the proved import (coord/C27-R-cove-import.md). The first
# script an agent LANDS into Cove is not, and a later `chmod +x` + land is dropped with a
# clean reply -- the exact consequence that item recorded and that 1591 was meant to fix.
#
# This fixture passes when a landed chmod and a landed symlink survive a fresh checkout.
# Usage: tools/fuzz/regress/land_drops_file_modes.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); Q=
cleanup() { [ -n "$Q" ] && kill "$Q" 2>/dev/null; rm -rf "$T"; }
trap cleanup EXIT
cd "$T" || exit 1
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S/src A
printf 'plain\n' > S/src/a.txt
printf '#!/bin/sh\necho hi\n' > S/src/s.sh
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail seed
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > s.log 2>&1 & Q=$!
i=0; while [ $i -lt 300 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

(cd A && $M workspace new w --base 1 --remote $URL >/dev/null 2>&1) || fail "ws"
chmod +x A/ws/w/s.sh
ln -sfn a.txt A/ws/w/link.txt
echo "before land: s.sh=$(stat -c%a A/ws/w/s.sh), link -> $(readlink A/ws/w/link.txt)"
out=$(cd A && $M land --agent x --intent "exec bit and a symlink" w --remote $URL 2>&1)
echo "land exit=$?: $(printf '%s' "$out" | head -2 | tr '\n' ' ')"

(cd A && $M workspace new w2 --base head --remote $URL >/dev/null 2>&1) || fail "ws2"
mode=$(stat -c%a A/ws/w2/s.sh 2>/dev/null)
link=$(readlink A/ws/w2/link.txt 2>/dev/null || echo '<not a symlink>')
modes=$(cat A/ws/w2/.mochi/modes 2>/dev/null | tr '\n' ';')
echo "fresh checkout: s.sh=$mode, link = $link, .mochi/modes = [$modes]"

bad=0
case "$mode" in 7*) ;; *) echo "  the landed executable bit is gone"; bad=1 ;; esac
[ "$link" = "a.txt" ] || { echo "  the landed symlink is gone"; bad=1; }
if [ "$bad" = 0 ]; then
  echo "ok: a landed chmod and a landed symlink survive a fresh checkout"
  exit 0
fi
echo "REPRODUCED: mochi land did not capture file modes; the reply was clean"
exit 1
