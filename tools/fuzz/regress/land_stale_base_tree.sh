#!/bin/sh
# Both base selectors name an immutable checkout. Stale submissions must stay private.
. "$(dirname "$0")/../checked_store.sh"
set -eu
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}
D=${2:-$B/mochid}
T=$(mktemp -d); PID=
trap 'if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || :; wait "$PID" 2>/dev/null || :; fi; rm -rf "$T"' EXIT
unset MOCHI_REMOTE
cd "$T"
mkdir src S L C
echo A1 >src/a.txt
echo B1 >src/b.txt
checked_store "$M" S src
cp -R S/.mochi L/.mochi
port=$(python3 "$B/../../../../tools/remote/free_port.py")
url=http://127.0.0.1:$port
(cd S && exec "$D" serve --port "$port") >server.log 2>&1 & PID=$!
for i in $(seq 200); do grep -q 'ready on' server.log && break; sleep .1; done
grep -q 'ready on' server.log || { cat server.log; exit 1; }
exercise() {
  store=$1; shift
  "$M" workspace new mine --base head "$@"
  "$M" workspace new numbered --base 1 "$@"
  "$M" workspace new other --base 1 "$@"
  echo B2-newer >ws/other/b.txt
  echo C1 >ws/other/c.txt
  "$M" land other "$@"
  for ws in mine numbered; do
    echo A2 >"ws/$ws/a.txt"
    stale_proposal "$M" "$store" "$ws" a.txt "$@"
    test "$(cat "ws/$ws/b.txt")" = B1
    test ! -e "ws/$ws/c.txt"
  done
  "$M" refresh mine "$@"
  "$M" land mine --json "$@" >land.json
  grep -Fq '"flags":["clean"]' land.json
  for base in 3 head; do
    "$M" workspace new "at$base" --base "$base" "$@"
    test "$(cat "ws/at$base/a.txt")" = A2
    test "$(cat "ws/at$base/b.txt")" = B2-newer
    test "$(cat "ws/at$base/c.txt")" = C1
  done
}
(cd L && exercise .)
(cd C && exercise ../S --remote "$url")
echo 'land_stale_base_tree: pass'
