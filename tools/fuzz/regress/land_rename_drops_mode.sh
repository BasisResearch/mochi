#!/bin/sh
# Regression: the SECOND HALF of C27-R-land-drops-modes. Renaming a file that already
# has a mode drops it. An imported executable renamed in a workspace and landed checks
# out as a plain 644 file, and a renamed symlink checks out as a plain file holding its
# target -- both with a clean reply.
#
# Measured on 1613 against a Cove store re-imported with the modes-aware mogi:
#   baseline:            autoformat=755   terminfo/78 -> x      (69 mode lines)
#   rename both, land:   change 125 submitted / change 125 landed
#   fresh checkout:      autoformat2=644  terminfo/78b = plain  (67 mode lines)
#   untouched control:   benchmark.py=755
# Verified with NO byte edit in the landing, so the edit path is not implicated:
# editing an executable's bytes KEEPS its bit (755, still named in .mochi/modes). It is
# renaming that loses it.
#
# Mechanically this is the same shape as the refresh byte-loss family: a rename creates a
# NEW KEY at the destination and nothing carries the source's mode onto it. So a fix that
# only makes `chmod` on an existing path into a mode op will not close this half --
# which is why both halves are one item and both fixtures are in the gate.
#
# Self-contained: a native Mochi snapshot and mode ops seed the same three files.
# Usage: tools/fuzz/regress/land_rename_drops_mode.sh [MOCHI] [MOCHID]
set -u
R=$(cd "$(dirname "$0")/../../.." && pwd)
B=$R/spec/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); Q=
cleanup() {
  if [ -n "$Q" ]; then kill "$Q" 2>/dev/null || true; wait "$Q" 2>/dev/null || true; fi
  rm -rf "$T"
}
trap cleanup EXIT
cd "$T" || exit 1
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

# Snapshot the target text as an ordinary file, then give it the link mode through
# the same primitive the importer uses. Keep the rename assertions below intact.
mkdir -p src S A
printf '#!/bin/sh\necho hi\n' > src/run.sh
printf 'plain\n' > src/p.txt
printf 'p.txt' > src/link
(cd S && "$M" init >/dev/null && "$M" snapshot --agent setup --intent "mode fixture" ../src >/dev/null) || fail "snapshot"
cat > "$T/modes.lean" <<'LEAN'
import Mochi.Impl.Fast.Cli
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast
def main (args : List String) : IO Unit := do
  let root : System.FilePath := args.head!
  let ob ← IO.FS.readBinFile (root / ".mochi/objects")
  let lb ← IO.FS.readBinFile (root / ".mochi/log")
  let .ok st := FState.load ob.toList lb.toList | throw (IO.userError "fixture load")
  let some places := TreeK.flatten ⟨(st.headView.get treePath).treeOps.toList⟩
    | throw (IO.userError "fixture tree")
  let mut modes := []
  for (name, kind) in [("run.sh", Tree.Kind.exe), ("link", Tree.Kind.link)] do
    let some (f, p, n) := places.find? (fun (_, _, n) => n == name)
      | throw (IO.userError s!"fixture missing {name}")
    modes := modes ++ [(f, p, n, kind)]
  let .ok (_, acts) := st.doChmods modes "setup" "fixture modes"
    | throw (IO.userError "fixture mode change")
  for a in acts do
    if let .append p bs := a then
      let h ← IO.FS.Handle.mk (root / p) .append
      h.write bs.toByteArray
LEAN
(cd "$R/spec" && env LEAN_NUM_THREADS=6 nice lake env lean --run "$T/modes.lean" "$T/S") || fail "native modes"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > s.log 2>&1 & Q=$!
i=0; while [ $i -lt 300 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

(cd A && $M workspace new w --base head --remote $URL >/dev/null 2>&1) || fail "ws"
base_mode=$(stat -c%a A/ws/w/run.sh 2>/dev/null)
base_link=$(readlink A/ws/w/link 2>/dev/null || echo '<plain>')
echo "baseline: run.sh=$base_mode link -> $base_link"
case "$base_mode" in 7*) ;; *) fail "the fixture is vacuous: native mode ops did not set run.sh executable" ;; esac
[ "$base_link" = "p.txt" ] || fail "the fixture is vacuous: native mode ops did not make a symlink"

# rename both, change nothing else
mv A/ws/w/run.sh A/ws/w/run2.sh
mv A/ws/w/link A/ws/w/link2
out=$(cd A && $M land --agent x --intent "rename an executable and a symlink" w --remote $URL 2>&1)
echo "land exit=$?: $(printf '%s' "$out" | head -2 | tr '\n' ' ')"
(cd A && $M workspace new w2 --base head --remote $URL >/dev/null 2>&1) || fail "ws2"
new_mode=$(stat -c%a A/ws/w2/run2.sh 2>/dev/null)
new_link=$(readlink A/ws/w2/link2 2>/dev/null || echo '<plain file>')
echo "after the rename: run2.sh=$new_mode link2 = $new_link"
echo "  .mochi/modes = [$(cat A/ws/w2/.mochi/modes 2>/dev/null | tr '\n' ';')]"

bad=0
case "$new_mode" in 7*) ;; *) echo "  the renamed executable lost its bit"; bad=1 ;; esac
[ "$new_link" = "p.txt" ] || { echo "  the renamed symlink became a plain file"; bad=1; }
if [ "$bad" = 0 ]; then
  echo "ok: a rename keeps the executable bit and the symlink"
  exit 0
fi
echo "REPRODUCED: landing a rename dropped the file's mode; the reply was clean"
exit 1
