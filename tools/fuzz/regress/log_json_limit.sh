#!/bin/sh
# Regression: `mochi log -n N --json` ignores N and sends the WHOLE log.
#
# `remoteRead` parses the limit -- `| ["log", "-n", n] => n.toNat?.map fun k =>
# ("changes", k)` -- and then throws it away, because the endpoint it picks for
# `--json` carries no limit (`if json then "log-json"`), and the route table maps
# a bare `log-json` to `(true, 0)`. `LogAll.body`'s JSON branch then renders
# `rowsObjects` over every change, while the text branch takes `n` of them. The
# local path (`localLog`) shares that renderer, so it ignored N as well.
#
# The cost is not cosmetic. On the Mochi store at change 2153, measured against
# production on vibux:
#
#   mochi log -n 1 --json   3,408 ms   1,422,785 bytes   2,153 changes
#   mochi log -n 1            101 ms         182 bytes       1 change
#
# -- a 34x slower answer, 7,800x the bytes, to the same question, and the daemon
# allocates about 200 MB answering it (`grow_mb` up to 207 per call on the read
# lane). Twenty-five such calls landed on production in fifteen minutes.
#
# `rowsRd` reads EVERY object and builds a path list for each, where the text
# route's `textRd` reads only the objects it prints; that is the whole difference.
#
# What must hold, and what this checks:
#   1. `-n N --json` returns exactly N changes, remote and local.
#   2. They are the SAME changes, in the same order, as `-n N` without --json.
#   3. A BARE `mochi log --json` still returns the whole log -- tools/decl_measure
#      and the crash tests read it that way, and `-n 0` means all.
# Usage: tools/fuzz/regress/log_json_limit.sh [MOCHI] [MOCHID]
. "$(dirname "$0")/../checked_store.sh"
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); trap 'kill $SPID 2>/dev/null; rm -rf "$T"' EXIT
cd "$T" || exit 1
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
fail() { echo "FAIL: $*"; exit 1; }

mkdir -p S/src
printf 'v1\n' >S/src/f1.txt
checked_store "$M" S S/src || fail genesis
(cd S && "$M" workspace new writer --base head >/dev/null) || fail workspace
i=2; while [ $i -le 6 ]; do
  printf 'v%s\n' "$i" > "S/ws/writer/f$i.txt"
  (cd S && "$M" land --agent t --intent "change $i" writer >/dev/null) || fail "land $i"
  i=$((i+1))
done
echo tok > token; export MOCHI_TOKEN=tok
(cd S && exec "$D" serve --port $PORT --token-file ../token) > serve.log 2>&1 & SPID=$!
i=0; while [ $i -lt 200 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.05; done

ids() { grep -o '"id":[0-9]*' | sed 's/"id"://' | tr '\n' ' '; }

# 1 + 2: the limit is obeyed and names the text log's changes, remote and local
for N in 1 2 3; do
  want=$(cd S && $M log -n $N --remote $URL | awk '{print $1}' | tr '\n' ' ')
  [ "$(echo "$want" | wc -w)" = "$N" ] || fail "the text log of -n $N gave '$want', not $N lines"
  got=$(cd S && $M log -n $N --json --remote $URL | ids)
  [ "$got" = "$want" ] || fail "remote -n $N --json gave ids '$got'; the text log says '$want'"
  gotl=$(cd S && $M log -n $N --json | ids)
  [ "$gotl" = "$want" ] || fail "local -n $N --json gave ids '$gotl'; the text log says '$want'"
done

# 3: a bare --json, and -n 0, are still the whole log in store order
all='1 2 3 4 5 6 '
for got in "$(cd S && $M log --json --remote $URL | ids)" \
           "$(cd S && $M log --json | ids)" \
           "$(cd S && $M log -n 0 --json --remote $URL | ids)" \
           "$(cd S && $M log -n 0 --json | ids)"; do
  [ "$got" = "$all" ] || fail "an unlimited --json log gave '$got', not the whole log '$all'"
done

echo "PASS: mochi log -n N --json returns N changes, and a bare --json still returns all"
