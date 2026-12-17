#!/bin/sh
# Regression: a REFRESH does not carry modes, and the next landing from that workspace
# REVERTS another agent's mode change, silently.
#
#   A: chmod +x script.sh, land            -> main has script.sh executable
#   B: refresh onto A's change             -> B's .mochi/modes is EMPTY and B's
#                                             script.sh is NOT executable
#   B: land an UNRELATED byte edit          -> exit 0, "flags: clean"
#   fresh checkout of main                 -> script.sh is NOT executable
#
# MECHANISM: `refreshOn` never writes `.mochi/modes` -- all three writes of it are in
# checkout-shaped functions (checkoutActs, checkoutActsF, checkoutMark) -- so a refreshed
# workspace's modes file still describes the OLD base. `walkModes` then reports the file
# as plain, `modeOpsFor` sees that differ from the new state's `exe`, and the landing
# emits a mode op DROPPING the bit. The land-side machinery that C27-R-modes-land added
# to capture a chmod becomes the thing that reverts one.
#
# This is cross-agent and needs no conflict: B edits a DIFFERENT file and is told nothing.
# On a store like Cove (68 executables and a symlink) one refresh-then-land by any agent
# strips every mode on main.
#
# Usage: tools/fuzz/regress/refresh_drops_modes.sh   (after `lake build mochi mochid`)
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=$B/mochi; D=$B/mochid
[ -x "$M" ] && [ -x "$D" ] || { echo "FAIL: build mochi and mochid first"; exit 1; }
T=$(mktemp -d); Q=
cleanup() { [ -n "$Q" ] && kill "$Q" 2>/dev/null; rm -rf "$T"; }
trap cleanup EXIT
cd "$T" || exit 1
P=$((24000 + $$ % 6000)); U=http://127.0.0.1:$P
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S/src A
printf '#!/bin/sh\necho hi\n' > S/src/script.sh
printf 'plain\n' > S/src/other.txt
printf 'target\n' > S/src/target.txt
(cd S && $M init >/dev/null && $M snapshot --agent setup src >/dev/null) || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $P --token-file ../token) > s.log 2>&1 & Q=$!
i=0; while [ $i -lt 300 ]; do curl -s -o /dev/null "$U/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done
[ $i -lt 300 ] || fail "the daemon did not start"

(cd A && $M workspace new wa --base 1 --remote $U >/dev/null 2>&1) || fail "workspace wa"
(cd A && $M workspace new wb --base 1 --remote $U >/dev/null 2>&1) || fail "workspace wb"
chmod +x A/ws/wa/script.sh
# the symlink half too: a fix that carries the exec bit but not the link would otherwise
# pass this fixture and still lose data (C27-R-land-drops-modes showed they differ -- a
# dropped symlink checks out as a plain file holding its target)
ln -s target.txt A/ws/wa/alias
(cd A && $M land --agent a --intent "chmod +x and a symlink" wa --remote $U >/dev/null 2>&1) || fail "A's land"

# not vacuous: A's chmod really is on main before B touches anything
(cd A && $M workspace new wcheck --base head --remote $U >/dev/null 2>&1) || fail "check checkout"
grep -q "exe script.sh" A/ws/wcheck/.mochi/modes 2>/dev/null \
  || fail "the fixture is vacuous: A's chmod did not land in the first place"
grep -q "link alias" A/ws/wcheck/.mochi/modes 2>/dev/null \
  || fail "the fixture is vacuous: A's symlink did not land in the first place"

(cd A && $M refresh wb --remote $U >/dev/null 2>&1) || fail "B's refresh"
if ! grep -q "exe script.sh" A/ws/wb/.mochi/modes 2>/dev/null; then
  echo "  (observed) a refreshed workspace's .mochi/modes does not name the mode: STALE"
fi
printf 'plain\nB edit\n' > A/ws/wb/other.txt
(cd A && $M land --agent b --intent "unrelated edit" wb --remote $U >/dev/null 2>&1) || fail "B's land"

(cd A && $M workspace new wd --base head --remote $U >/dev/null 2>&1) || fail "final checkout"
kept_exe=no; kept_link=no
grep -q "exe script.sh" A/ws/wd/.mochi/modes 2>/dev/null && kept_exe=yes
grep -q "link alias" A/ws/wd/.mochi/modes 2>/dev/null && kept_link=yes
if [ "$kept_exe" = yes ] && [ "$kept_link" = yes ]; then
  echo "refresh keeps modes: ok (exec bit and symlink both survived)"
  exit 0
fi
echo "REPRODUCED: B refreshed, landed an unrelated edit, and A's modes are gone from main \
(exec bit kept: $kept_exe, symlink kept: $kept_link)"
exit 1
