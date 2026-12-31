#!/bin/sh
# Neither workspace creation nor refresh publishes a revision.
. "$(dirname "$0")/../fuzz/checked_store.sh"
set -eu
R=$(cd "$(dirname "$0")/../.." && pwd)
M=${MOCHI:-$R/spec/.lake/build/bin/mochi}
T=$(mktemp -d)
PID=
trap 'if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || :; wait "$PID" 2>/dev/null || :; fi; rm -rf "$T"' EXIT
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE
fail() { echo "FAIL: $*"; exit 1; }
mkdir "$T/source" "$T/seed"
echo 'base a' > "$T/source/a.txt"
echo 'base b' > "$T/source/b.txt"
checked_store "$M" "$T/seed" "$T/source"
(cd "$T/seed"
 "$M" workspace new writer --base head
 echo alice >ws/writer/a.txt
 "$M" land writer
 echo bob >ws/writer/b.txt
 "$M" land writer)
for mode in local serve; do
  for operation in new refresh; do
    for format in text json; do
      D=$T/$mode-$operation-$format
      mkdir -p "$D/store" "$D/source" "$D/client"
      cd "$D/store"
      cp -R "$T/seed/.mochi" .
      before=$(cksum .mochi/objects .mochi/log)
      if [ "$mode" = local ]; then "$M" workspace new keep --base 1 >/dev/null; fi
      # For the remote fixture, create its client workspace through Mochi.
      if [ "$mode" != local ]; then
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
        PORT=$(python3 "$R/tools/remote/free_port.py")
        URL=http://127.0.0.1:$PORT
        "$R/spec/.lake/build/bin/mochid" serve --port "$PORT" >../daemon.log 2>&1 & PID=$!
        for i in $(seq 100); do grep -q ready ../daemon.log && break; sleep .1; done
        grep -q ready ../daemon.log || fail 'daemon did not start'
        cd "$D/client"
        "$M" workspace new keep --base 1 --remote "$URL" >/dev/null
      fi
      cli() {
        if [ "$mode" != local ]; then "$M" "$@" --remote "$URL"
        else "$M" "$@"; fi
      }
      set --
      [ "$format" = text ] || set -- --json
      if [ "$operation" = new ]; then
        cli workspace new combined --base head "$@" >"$D/out" 2>"$D/err"
        WS=combined
      else
        cli refresh keep "$@" >"$D/out" 2>"$D/err"
        WS=keep
      fi
      [ "$(cat ws/$WS/.mochi/base)" = 3 ] || fail "$mode/$operation/$format did not read head 3"
      [ "$(cat ws/$WS/a.txt)" = alice ] || fail 'lost Alice'
      [ "$(cat ws/$WS/b.txt)" = bob ] || fail 'lost Bob'
      if [ "$format" = text ]; then
        if grep -Eq 'merge change|change [0-9]+ landed' "$D/err" "$D/out"; then fail "claimed a merge"; fi
      else
        [ ! -s "$D/err" ] || fail 'JSON has unsolicited stderr'
        [ "$(wc -l <"$D/out")" = 1 ] || fail 'JSON is not one line'
        grep -q '"ok":true' "$D/out" || fail 'bad JSON result'
      fi
      # An explicit base is a checkout, without the automatic-merge notice.
      cli workspace new numbered --base 1 >"$D/out" 2>"$D/err"
      [ ! -s "$D/err" ] || fail 'explicit base got automatic-merge notice'
      test "$before" = "$(cd "$D/store" && cksum .mochi/objects .mochi/log)" || fail "checkout or refresh wrote"
      if [ -n "$PID" ]; then kill "$PID"; wait "$PID" 2>/dev/null || :; PID=; fi
    done
  done
done
echo 'read-only checkouts: local/loaded/mapped new/refresh text/JSON, PASS'
