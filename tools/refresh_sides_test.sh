#!/bin/sh
# Check both sides after a private refusal and a never-submitted edit.
. "$(dirname "$0")/fuzz/checked_store.sh"
set -u
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
[ -x "$M" ] && [ -x "$D" ] || { echo "refresh sides: skipped (no binaries; lake build mochi mochid)"; exit 0; }
T=$(mktemp -d); trap 'kill $SPID 2>/dev/null; rm -rf "$T"' EXIT
cd "$T" || exit 1
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S/src A Bu K
printf 'g0\n' > S/src/g.txt
checked_store "$M" "S" "S/src" || fail "seed"
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

(cd A  && $M workspace new a --base 1 --remote $URL >/dev/null 2>&1) || fail "ws a"
(cd Bu && $M workspace new b --base 1 --remote $URL >/dev/null 2>&1) || fail "ws b"
(cd K  && $M workspace new k --base 1 --remote $URL >/dev/null 2>&1) || fail "ws k"

printf 'g-from-a\n' > A/ws/a/g.txt
(cd A && $M land --agent a --intent "a edits g" a --remote $URL >/dev/null) || fail "land a"
printf 'g-from-b\n' > Bu/ws/b/g.txt
(cd Bu && stale_proposal "$M" ../S b g.txt --remote "$URL") || fail "stale submit"
printf 'K-KEEP-G\n' > K/ws/k/g.txt
for pair in Bu/b K/k; do
  dir=$(dirname "$pair"); name=$(basename "$pair")
  before=$(cksum "$dir/ws/$name/g.txt" "$dir/ws/$name/.mochi/base")
  out=$(cd "$dir" && "$M" refresh "$name" --remote "$URL" --json); rc=$?
  [ "$rc" = 3 ] || fail "refresh $name: $rc $out"
  echo "$out" | grep -Fq '"sides":[{"path":"g.txt"' || fail "missing side"
  echo "$out" | grep -Fq 'g-from-a' || fail "main side lost"
  echo "$out" | grep -Fq "$(cat "$dir/ws/$name/g.txt")" || fail "workspace side lost"
  [ "$before" = "$(cksum "$dir/ws/$name/g.txt" "$dir/ws/$name/.mochi/base")" ] || fail "workspace changed"
  [ ! -e "$dir/ws/$name/.mochi/conflicts" ] || fail "refusal wrote recovery data"
done
echo "refresh sides: ok"
