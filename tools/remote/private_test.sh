#!/bin/sh
# Private projects (board H12): a private project answers NOTHING without its token, and a
# public one is unaffected. Both directions, against a real daemon on a scratch store.
#
#   sh tools/remote/private_test.sh [PATH-TO-mochid] [PATH-TO-mochi]
#
# The second direction is the one that matters as much as the first: a flag that turned
# EVERY project private would pass a test that only checked the refusals.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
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
mkdir "$T/src"
python3 -B "$R/tools/fuzz/checked_genesis.py" --mochi "$CLI" --mochid "$BIN" \
  --store "$T/store" --source "$T/src" --env "$T/genesis.env" >/dev/null || exit 1
. "$T/genesis.env"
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

echo "== the client: with the token every command works, without it none does =="
# The routes above were tested with curl, and the client itself was not: its reads sent no
# token, so no client could open a private project at all.
U=http://127.0.0.1:$PORT_PRIV; C=$T/client; mkdir -p "$C/home/.config/mochi" "$C/none"
cli() { ( cd "$C" && env -u MOCHI_TOKEN HOME="$C/home" "$CLI" "$@" ) > "$T/cli.out" 2>&1 && echo ok || echo no; }
check "log, no token"        "$(cli log --remote "$U")" no
check "clone --head, no token" "$(cli clone --head "$U" "$C/c0")" no
printf 'nope\n' > "$C/home/.config/mochi/token"
check "log, wrong token"     "$(cli log --remote "$U")" no
check "the refusal says why" "$(grep -c 'this project is private' "$T/cli.out")" 1
check "mirror, wrong token"  "$(cli mirror "$C/m0" --remote "$U")" no
check "mirror refused as 401" "$(grep -c 'error: 401' "$T/cli.out" || true)" 1
printf '%s\n' "$TOKEN" > "$C/home/.config/mochi/token"
check "workspace new"        "$(cli workspace new w --base head --remote "$U")" ok
echo hello > "$C/ws/w/hello.txt"
check "land"                 "$(cli land --agent t --intent 'a private change' w --remote "$U")" ok
check "log"                  "$(cli log --remote "$U")" ok
check "log names the change" "$(grep -c 'a private change' "$T/cli.out")" 1
check "show"                 "$(cli show hello.txt --remote "$U")" ok
echo changed > "$C/ws/w/hello.txt"
check "diff"                 "$(cli diff w --remote "$U")" ok
check "diff shows the edit"  "$(grep -c '^+changed$' "$T/cli.out")" 1
printf 'nope\n' > "$C/home/.config/mochi/token"
check "diff, wrong token"    "$(cli diff w --remote "$U")" no
check "status, wrong token"  "$(cli workspace status w --remote "$U")" no
printf '%s\n' "$TOKEN" > "$C/home/.config/mochi/token"
check "status"               "$(cli workspace status w --remote "$U")" ok
echo hello > "$C/ws/w/hello.txt"
check "refresh"              "$(cli refresh w --remote "$U")" ok
# mochid serves no /api/mirror today (404, public or private); what is checked is the token
cli mirror "$C/m1" --remote "$U" >/dev/null
check "mirror sends the token" "$(grep -c 'error: 401' "$T/cli.out" || true)" 0
check "clone --head"         "$(cli clone --head "$U" "$C/c1")" ok
check "clone"                "$(cli clone "$U" "$C/c2")" ok
check "clone --head has the file" "$(cat "$C/c1/hello.txt" 2>/dev/null)" hello
# a full clone is the store alone; its files come from `mochi show` or a workspace
check "clone has the file"   "$(cd "$C/c2" && "$CLI" show hello.txt 2>/dev/null)" hello
mv "$C/home/.config/mochi/token" "$C/tok"
check "MOCHI_TOKEN alone"    "$( ( cd "$C" && MOCHI_TOKEN=$TOKEN HOME="$C/home" "$CLI" log --remote "$U" ) >/dev/null 2>&1 && echo ok || echo no)" ok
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

echo "== a project switched to private stops publishing its pages =="
# Disabling mochi-mirror@NAME.path stops the rebuilds; it does not take the last build off
# the disk, and Caddy serves the tree as static files. unpublish_pages is what closes that,
# and this is the half of the feature that DELETES, so it is tested rather than trusted.
W=$T/www
mkdir -p "$W/notes/raw/a" "$W/notes/change" "$W/.old-notes" "$W/statements" "$W/mochi/raw"
echo secret   > "$W/notes/index.html"
echo secret   > "$W/notes/raw/a/file.txt"
echo secret   > "$W/notes/bundle.json"
echo secret   > "$W/statements/notes.json"
echo public-ok > "$W/mochi/index.html"
echo public-ok > "$W/statements/mochi.json"
# `project` needs a registry and a mochid; call the function directly instead, which is
# what install.sh does, with MOCHI_WWW pointing at the scratch tree.
MOCHI_BIN_DIR=$(dirname "$BIN") MOCHI_WWW="$W" sh -c '
  . "'"$(cd "$(dirname "$0")/../site/mochid" && pwd)"'/mochi-project-env"
  unpublish_pages notes' > "$T/unpub.out" 2>&1 || { echo "  FAIL unpublish_pages errored"; cat "$T/unpub.out"; fail=1; }
for gone in "$W/notes" "$W/.old-notes" "$W/statements/notes.json"; do
  if [ -e "$gone" ]; then printf '  FAIL %-30s still there\n' "${gone#$W/}"; fail=1
  else printf '  ok   %-30s removed\n' "${gone#$W/}"; fi
done
for kept in "$W/mochi/index.html" "$W/statements/mochi.json"; do
  if [ -e "$kept" ]; then printf '  ok   %-30s kept\n' "${kept#$W/}"
  else printf '  FAIL %-30s was removed, and it is PUBLIC\n' "${kept#$W/}"; fail=1; fi
done
# repeating it is not an error: install.sh runs on every deploy
MOCHI_WWW="$W" sh -c '
  . "'"$(cd "$(dirname "$0")/../site/mochid" && pwd)"'/mochi-project-env"
  unpublish_pages notes' >/dev/null 2>&1 &&
  printf '  ok   %-30s repeating is fine\n' "unpublish_pages" ||
  { echo "  FAIL repeating unpublish_pages failed"; fail=1; }
# and it refuses a name that would escape the tree
MOCHI_WWW="$W" sh -c '
  . "'"$(cd "$(dirname "$0")/../site/mochid" && pwd)"'/mochi-project-env"
  unpublish_pages ../mochi' >/dev/null 2>&1 &&
  { echo "  FAIL unpublish_pages accepted ../mochi"; fail=1; } ||
  printf '  ok   %-30s refused\n' "a name with a slash"
[ -e "$W/mochi/index.html" ] || { echo "  FAIL ../mochi escaped the tree"; fail=1; }

echo "== the health view reads the registry's column, and fails closed =="
# tools/health/registry.py used a `projects.private` sidecar before the column existed.
# It reads the column now and unions the sidecar with it. The case that matters is the
# FILE FALLBACK -- the path taken when `mochid projects list` cannot run, which is when
# things are already wrong and is exactly where reading a private project as public
# would be worst.
python3 - "$T" <<'PYEOF' || { echo "  FAIL the health view's privacy checks failed"; fail=1; }
import os, sys
sys.path.insert(0, os.path.join(os.getcwd(), "tools/health"))
import registry
d = sys.argv[1]
reg = os.path.join(d, "hreg")
ok = True
def check(what, got, want):
    global ok
    if got == want: print("  ok   %-30s %s" % (what, got))
    else: print("  FAIL %-30s got %r want %r" % (what, got, want)); ok = False

open(reg, "w").write("mochi 7878 BasisResearch/mochi main\n"
                     "cove  7879 kiranandcode/cove cove public\n"
                     "notes 7881 - main private\n")
rows = registry.projects(registry=reg, mochid="/nonexistent")
check("file fallback: notes", [r["private"] for r in rows if r["name"] == "notes"], [True])
check("file fallback: public ones", registry.public_names(rows), ["mochi", "cove"])

open(os.path.join(d, "projects.private"), "w").write("cove\n")
rows = registry.projects(registry=reg, mochid="/nonexistent")
check("the sidecar still counts", sorted(r["name"] for r in rows if r["private"]), ["cove", "notes"])
os.remove(os.path.join(d, "projects.private"))

# A typo the binary would have refused outright must NOT read as public here.
open(reg, "w").write("mochi 7878 a/b main\nnotes 7881 - main privte\n")
rows = registry.projects(registry=reg, mochid="/nonexistent")
check("a typo reads as private", [r["private"] for r in rows if r["name"] == "notes"], [True])
sys.exit(0 if ok else 1)
PYEOF

[ $fail -eq 0 ] && echo "private_test: ok" || echo "private_test: FAILED"
exit $fail
