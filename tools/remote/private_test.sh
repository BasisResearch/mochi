#!/bin/sh
# Private projects (board H12): a private project answers NOTHING without its token, and a
# public one is unaffected. Both directions, against a real daemon on a scratch store.
#
#   sh tools/remote/private_test.sh [PATH-TO-mochid] [PATH-TO-mochi]
#
# The second direction is the one that matters as much as the first: a flag that turned
# EVERY project private would pass a test that only checked the refusals.
set -eu
BIN=${1:-spec/.lake/build/bin/mochid}
CLI=${2:-spec/.lake/build/bin/mochi}
[ -x "$BIN" ] || { echo "private_test: no mochid at $BIN" >&2; exit 2; }
case "$BIN" in /*) ;; *) BIN=$PWD/$BIN ;; esac
case "$CLI" in /*) ;; *) CLI=$PWD/$CLI ;; esac

T=$(mktemp -d "${TMPDIR:-/tmp}/private_test.XXXXXX")
PORT_PRIV=${MOCHI_TEST_PORT_PRIV:-39881}
PORT_PUB=${MOCHI_TEST_PORT_PUB:-39882}
pids=""
cleanup() { for p in $pids; do kill "$p" 2>/dev/null || true; done; rm -rf "$T"; }
trap cleanup EXIT INT TERM

# A store with one change, so the read routes have something to answer.
mkdir -p "$T/store" && (cd "$T/store" && "$CLI" init >/dev/null 2>&1)
TOKEN=private-test-token
printf '%s' "$TOKEN" > "$T/token"

# The routes a private project must refuse. /api/ckpt/log is here on purpose: a
# checkpoint clone streams a whole store, so it is the worst one to leave open.
ROUTES="/api/cli/log-json /api/project /api/headck /api/ckpt/log /api/cli/log/2 /api/forge/histories-path"

boot() { # boot PORT [FLAGS...]
  port=$1; shift
  ( cd "$T/store" && exec "$BIN" serve --port "$port" --token-file "$T/token" "$@" ) \
    > "$T/mochid-$port.log" 2>&1 &
  pids="$pids $!"
  n=0
  while [ $n -lt 600 ]; do
    grep -q "^mochid: ready on" "$T/mochid-$port.log" 2>/dev/null && return 0
    n=$((n + 1)); sleep 0.25
  done
  echo "private_test: the daemon on $port did not come up" >&2
  tail -5 "$T/mochid-$port.log" >&2
  return 1
}
code() { curl -sS -o /dev/null -w '%{http_code}' --max-time 30 "$@" 2>/dev/null || echo 000; }

fail=0
check() { # check WHAT GOT WANT
  if [ "$2" = "$3" ]; then printf '  ok   %-30s %s\n' "$1" "$2"
  else printf '  FAIL %-30s got %s want %s\n' "$1" "$2" "$3"; fail=1; fi
}

# PUBLIC FIRST, to record what each route answers on this store. Hard-coding 200 would be
# wrong: a freshly `init`ed store has nothing for some routes and answers 404, which is
# not a privacy effect. What the gate actually checks is the runtime counterpart of
# `checkHeadP_public`: WITH the token, a private project answers exactly what a public
# one does; WITHOUT it, every route is 401.
echo "== public: what this store answers, as the baseline =="
boot "$PORT_PUB"
grep -q "public" "$T/mochid-$PORT_PUB.log" ||
  { echo "  FAIL the ready line does not say public" >&2; fail=1; }
for r in $ROUTES; do
  got=$(code "http://127.0.0.1:$PORT_PUB$r")
  echo "$r $got" >> "$T/public.codes"
  # 401 on a PUBLIC project would mean privacy had been applied to everything: that is
  # the regression this half exists to catch.
  if [ "$got" = 401 ]; then printf '  FAIL %-30s 401 on a PUBLIC project\n' "$r"; fail=1
  else printf '  ok   %-30s %s\n' "$r" "$got"; fi
done
for p in $pids; do kill "$p" 2>/dev/null || true; done; pids=""; sleep 2

echo "== private: every read refused without the token =="
boot "$PORT_PRIV" --private
grep -q "PRIVATE" "$T/mochid-$PORT_PRIV.log" ||
  { echo "  FAIL the ready line does not say PRIVATE" >&2; fail=1; }
for r in $ROUTES; do check "$r" "$(code "http://127.0.0.1:$PORT_PRIV$r")" 401; done
check "wrong token" \
  "$(code -H 'Authorization: Bearer nope' "http://127.0.0.1:$PORT_PRIV/api/cli/log-json")" 401

echo "== private + token: the same answers a public project gives =="
for r in $ROUTES; do
  want=$(awk -v r="$r" '$1==r{print $2}' "$T/public.codes")
  check "$r + token" \
    "$(code -H "Authorization: Bearer $TOKEN" "http://127.0.0.1:$PORT_PRIV$r")" "$want"
done
for p in $pids; do kill "$p" 2>/dev/null || true; done; pids=""; sleep 2

echo "== the registry: the fifth field, and what it keeps out of Caddy =="
cat > "$T/projects" <<'REG'
mochi 7878 BasisResearch/mochi main
notes 7881 - main private
REG
"$BIN" projects check "$T/projects" > "$T/check.out" 2>&1 || { echo "  FAIL check refused"; fail=1; }
grep -q "private: notes" "$T/check.out" ||
  { echo "  FAIL check does not report notes as private:"; cat "$T/check.out"; fail=1; }
"$BIN" projects list "$T/projects" > "$T/list.out" 2>&1
check "list says private" "$(awk '$1=="notes"{print $7}' "$T/list.out")" private
check "list says public"  "$(awk '$1=="mochi"{print $7}' "$T/list.out")" public
"$BIN" projects caddy "$T/projects" > "$T/caddy.out" 2>&1
check "caddy omits the private one" "$(grep -c 'notes' "$T/caddy.out" || true)" 0
check "caddy keeps the public one"  "$(grep -c 'handle /mochi/api/\*' "$T/caddy.out" || true)" 1
# a typo must be refused, not read as public
printf 'mochi 7878 a/b c\nnotes 7881 - main privte\n' > "$T/typo"
if "$BIN" projects check "$T/typo" >/dev/null 2>&1; then
  echo "  FAIL a typo in the fifth field was accepted"; fail=1
else printf '  ok   %-30s refused\n' "a typo in the fifth field"; fi

[ $fail -eq 0 ] && echo "private_test: ok" || echo "private_test: FAILED"
exit $fail
