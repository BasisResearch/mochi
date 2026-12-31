#!/bin/sh
# Regression: the whole log is answered from a GENERATION-KEYED memo, and the memo must
# not outlive its generation.
#
# `SPEED-log-json-whole-is-30pc-of-the-daemon`: the unlimited `/api/cli/log-json` is a
# median 2,212 ms and 2,897 calls a day on production -- 100 of the daemon's 335 busy
# minutes, 30% of everything it does -- for a log `/api/cli/log-all/20` answers in 14 ms.
# The reply is a function of the published generation, so `handleFoot` keeps it for as
# long as that generation lasts. Measured on a copy of the production store, head build:
#   before   1,840-2,146 ms every call
#   after    1,992 ms for the first call of a generation, then 14-16 ms
# with the body byte-identical at 1,003,005 bytes.
#
# The risk this file exists for is a STALE LOG: a memo that survives its generation would
# answer the log from before the landing, which is a wrong answer to the most-asked
# question on the server. So:
#   1. The whole log is right after a landing that happened while a memo was warm.
#   2. The limited routes are unaffected: they are not kept, because they already read
#      only what they print and their N comes from the client.
#   3. Only the JSON whole log is kept. `log-all/0` answers `no changes` rather than the
#      whole text log -- `n = 0` meaning `all` was the JSON branch's own bug, the one
#      `SPEED-log-json-ignores-n` fixed -- so there is no text memo to check, and this
#      file pins that reading of `log-all/0` so the two cannot drift back together.
#
# THROUGH A FOOTPRINT DAEMON (`serve --hot --footprint`), because that is the serve path
# production runs and the only one the memo is on; `log_json_limit.sh` covers the loaded
# path, which still computes the whole log per request.
# Usage: tools/fuzz/regress/log_json_memo.sh [MOCHI] [MOCHID]
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
fail_setup() { echo "setup: $1"; exit 2; }
[ -x "$M" ] || fail_setup "no mochi at $M (lake build mochi; check the exec bit)"
[ -x "$D" ] || fail_setup "no mochid at $D (lake build mochid; check the exec bit)"
T=$(mktemp -d)
# Reap by CWD under this run's directory, never by port: matching on --port has killed
# another agent's daemon that later took a port this harness had used.
cleanup() {
  for p in $(pgrep -x mochid 2>/dev/null); do
    case "$(readlink /proc/$p/cwd 2>/dev/null)" in "$T"/*) kill -9 "$p" 2>/dev/null ;; esac
  done
  rm -rf "$T"
}
trap cleanup EXIT INT TERM
cd "$T" || fail_setup "cannot enter $T"
unset MOCHI_REMOTE MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED
MOCHI_DISK_FLOOR=0; export MOCHI_DISK_FLOOR
PORT=$((23000 + $$ % 9000)); URL=http://127.0.0.1:$PORT
fail() { echo "REPRODUCED: $*"; exit 1; }

mkdir -p S/src || fail_setup "cannot make the store dir"
(cd S && $M init >/dev/null 2>&1) || fail_setup "mochi init failed"
i=1; while [ $i -le 4 ]; do
  printf 'v%s\n' "$i" > S/src/f$i.txt
  (cd S && $M snapshot --agent t --intent "change $i" src >/dev/null 2>&1) || fail_setup "snapshot $i"
  i=$((i+1))
done
echo tok > token; MOCHI_TOKEN=tok; export MOCHI_TOKEN
# The daemon's own lifetime is bounded: a trap cannot save us if this script is killed
# without a signal, which is how eight lab daemons once leaked overnight.
(cd S && exec timeout -s KILL 600 "$D" serve --hot --footprint --port $PORT --token-file ../token) > serve.log 2>&1 &
i=0; while [ $i -lt 600 ]; do
  curl -s -o /dev/null "$URL/api/project" 2>/dev/null && break
  i=$((i+1)); sleep 0.1
done
curl -s -o /dev/null "$URL/api/project" 2>/dev/null || { tail -3 serve.log; fail_setup "the daemon never answered"; }

ids() { grep -o '"id":[0-9]*' | sed 's/"id"://' | tr '\n' ' '; }

# Warm the memo, then ask again: a warm answer must be the same answer.
warm=$(curl -s "$URL/api/cli/log-json" | ids)
[ "$warm" = "1 2 3 4 " ] || fail "the first JSON whole log gave '$warm', not '1 2 3 4 '"
again=$(curl -s "$URL/api/cli/log-json" | ids)
[ "$again" = "$warm" ] || fail "the warm JSON whole log gave '$again' where the cold one gave '$warm'"

# 3: only the JSON whole log is kept, because log-all/0 is not a whole text log.
zero=$(curl -s "$URL/api/cli/log-all/0")
printf '%s' "$zero" | grep -q "no changes" \
  || fail "log-all/0 gave '$zero'; this harness and the memo both read it as 'no changes'"

# 2: a limited log is not kept and is unaffected, in either order against the memo.
lim=$(curl -s "$URL/api/cli/log-json/2" | ids)
[ "$(echo "$lim" | wc -w)" = "2" ] || fail "log-json/2 gave '$lim', not two changes"
still=$(curl -s "$URL/api/cli/log-json" | ids)
[ "$still" = "$warm" ] || fail "a limited log changed the whole log's answer to '$still'"

# 1: THE ONE THAT MATTERS. Land while both memos are warm; the whole log must grow.
$M workspace new w --base head --remote $URL >/dev/null 2>&1 || fail_setup "workspace new"
mkdir -p ws/w/src || fail_setup "cannot write in the workspace"
printf 'v5\n' > ws/w/src/f5.txt
[ -f ws/w/src/f5.txt ] || fail_setup "the workspace edit was not written"
LAND=$($M land --agent w --intent "change 5" w --remote $URL 2>&1)
printf '%s\n' "$LAND" | grep -qE 'change [0-9]+ landed' \
  || { printf '%s\n' "$LAND" | tail -3; fail_setup "the land produced no change"; }

i=0
while [ $i -lt 100 ]; do
  after=$(curl -s "$URL/api/cli/log-json" | ids)
  case "$after" in *" 5 "*|*" 5") break ;; esac
  i=$((i+1)); sleep 0.3
done
after=$(curl -s "$URL/api/cli/log-json" | ids)
case "$after" in
  *5*) echo "ok: the JSON whole log carries the new change ($after)" ;;
  *) fail "after a landing the JSON whole log is still '$after' -- the memo outlived its generation" ;;
esac
lim_after=$(curl -s "$URL/api/cli/log-json/1" | ids)
case "$lim_after" in *5*) echo "ok: the limited log carries it too" ;;
  *) fail "after a landing log-json/1 is '$lim_after', which does not name the new change" ;;
esac
echo "log_json_memo: pass"
