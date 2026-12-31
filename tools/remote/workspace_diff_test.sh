#!/bin/sh
# Diff is against the numbered workspace base, with the conflict-report hunks.
set -eu
R=$(cd "$(dirname "$0")/../.." && pwd)
M=${MOCHI:-$R/spec/.lake/build/bin/mochi}
PYTHON=${PYTHON:-python3}
T=$(mktemp -d)
PID=
trap 'if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || :; wait "$PID" 2>/dev/null || :; fi; rm -rf "$T"' EXIT
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHID_FOOTPRINT
fail() { echo "FAIL: $*"; exit 1; }
for mode in local loaded mapped socket; do
  D=$T/$mode
  mkdir -p "$D/store" "$D/source" "$D/client"
  cd "$D/store"
  printf 'one\ntwo\n' >../source/a.txt
  printf 'remove\n' >../source/gone.txt
  printf 'keep\n' >../source/keep.txt
  printf 'old\000bytes\n' >../source/bin.dat
  : >../source/empty-gone
  "$M" init >/dev/null
  "$M" snapshot ../source >/dev/null
  printf 'server-only\n' >../source/a.txt
  printf 'main-only\n' >../source/main-only.txt
  "$M" snapshot ../source >/dev/null
  URL=
  if [ "$mode" != local ]; then
    PORT=$("$PYTHON" -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1])')
    URL=http://127.0.0.1:$PORT
    if [ "$mode" = socket ]; then
      "$PYTHON" "$R/tools/remote/inetd.py" "$R/spec/.lake/build/bin/mochid" "$D/store" "$PORT" >../daemon.log 2>&1 & PID=$!
    else
      set -- --hot --no-mapped
      [ "$mode" != mapped ] || set -- --footprint
      "$R/spec/.lake/build/bin/mochid" serve "$@" --plan-pool 1 --port "$PORT" >../daemon.log 2>&1 & PID=$!
    fi
    for i in $(seq 100); do grep -q ready ../daemon.log && break; sleep .1; done
    grep -q ready ../daemon.log || fail "daemon $mode did not start"
    cd "$D/client"
  fi
  cli() {
    if [ -n "$URL" ]; then "$M" "$@" --remote "$URL"
    else "$M" "$@"; fi
  }
  cli workspace new dev --base 1 >/dev/null
  printf 'one\nthree\n' >ws/dev/a.txt
  printf 'new\377bytes\n' >ws/dev/bin.dat
  rm ws/dev/gone.txt ws/dev/empty-gone
  printf 'hello\n' >'ws/dev/new file.txt'
  : >ws/dev/empty-new
  printf 'not versioned\n' >ws/dev/.mochi/private
  state() {
    for f in "$D/store/.mochi/objects" "$D/store/.mochi/log" "$D/store/.mochi/head" "$D/store/.mochi/events.jsonl"; do
      [ ! -f "$f" ] || sha256sum "$f"
    done
    rg --files --hidden "ws/${1:-dev}" | LC_ALL=C sort | while IFS= read -r f; do sha256sum "$f"; done
  }
  state >"$D/before"
  cli diff dev >"$D/diff" 2>"$D/err" || fail "diff $mode: $(cat "$D/err")"
  [ ! -s "$D/err" ] || fail 'diff has unexpected stderr'
  grep -q '^-two$' "$D/diff" && grep -q '^+three$' "$D/diff" || fail 'wrong changed-file hunks'
  grep -q '^-remove$' "$D/diff" && grep -q '^+hello$' "$D/diff" || fail 'missing removal/addition'
  grep -q 'a/new file.txt b/new file.txt' "$D/diff" || fail 'path with spaces lost'
  grep -q 'a/empty-new b/empty-new' "$D/diff" || fail 'empty addition invisible'
  grep -q 'a/empty-gone b/empty-gone' "$D/diff" || fail 'empty removal invisible'
  grep -q 'Binary files differ' "$D/diff" || fail 'binary change invisible'
  ! grep -q 'server-only\|main-only\|not versioned' "$D/diff" || fail 'diff used main or internal metadata'
  cli diff dev --json >"$D/json"
  "$PYTHON" -c 'import json,sys; p=json.load(open(sys.argv[1])); assert p["base"]==1 and not p["clean"]; assert {x["path"]:x["kind"] for x in p["files"]}=={"a.txt":"changed","bin.dat":"changed","gone.txt":"removed","empty-gone":"removed","new file.txt":"added","empty-new":"added"}' "$D/json"
  (cd ws/dev && "$M" diff) >"$D/inside" 2>"$D/err" || fail "inferred workspace/remote $mode: $(cat "$D/err")"
  cmp "$D/diff" "$D/inside" || fail 'inferred workspace differs'
  state >"$D/after"
  cmp "$D/before" "$D/after" || fail 'diff changed the store or workspace'
  # The workspace already holds the server's copy of its base: no whole-tree download,
  # and the same report as the download gives once that copy is gone.
  fetched() { grep -c 'request id=.*kind=\(diff\|status\)-basis' "$D/daemon.log" || :; }
  if [ "$mode" = loaded ] || [ "$mode" = mapped ]; then
    [ "$(grep -c 'request id=.*kind=diff-basis' "$D/daemon.log" || :)" = 0 ] || fail 'diff downloaded a base the workspace holds'
    mv ws/dev/.mochi/status-basis "$D/held"
    cli diff dev >"$D/downloaded"
    [ "$(grep -c 'request id=.*kind=diff-basis' "$D/daemon.log" || :)" = 1 ] || fail 'diff without a held base did not download it'
    cmp "$D/diff" "$D/downloaded" || fail 'held and downloaded bases differ'
    mv "$D/held" ws/dev/.mochi/status-basis
    # A landing moves the base past the held copy: only the differing files are asked for.
    cli workspace new mover --base 2 >/dev/null
    printf 'landed\n' >ws/mover/moved.txt
    cli land --intent mover mover >/dev/null
    printf 'edited\n' >ws/mover/moved.txt
    was=$(fetched)
    cli diff mover >"$D/moved"
    grep -q '^-landed$' "$D/moved" && grep -q '^+edited$' "$D/moved" || fail 'moved base diff is wrong'
    [ "$(fetched)" = "$was" ] || fail 'diff downloaded the whole moved base'
    rm ws/mover/.mochi/status-basis; rm -f ws/mover/.mochi/status-tip
    cli diff mover >"$D/downloaded"
    cmp "$D/moved" "$D/downloaded" || fail 'moved base differs from the download'
  fi
  set +e
  "$M" diff dev --remote http://127.0.0.1:1 >"$D/out" 2>"$D/err"
  code=$?
  set -e
  [ "$code" = 1 ] && [ ! -s "$D/out" ] || fail 'unreachable remote did not refuse cleanly'
  ! grep -q 'error: error:' "$D/err" || fail 'duplicated error prefix'
  # The numbered base can itself be conflicted. Compare its checkout side,
  # exactly as workspace status does, without polluting strict status caches.
  cli workspace new alice --base 2 >/dev/null
  cli workspace new bob --base 2 >/dev/null
  printf 'alice side\n' >ws/alice/a.txt
  printf 'bob side\n' >ws/bob/a.txt
  cli land --intent alice alice >/dev/null
  set +e
  cli land --intent bob bob >"$D/land" 2>"$D/err"
  code=$?
  set -e
  [ "$code" = 3 ] || fail "expected conflicting land: $(cat "$D/err")"
  cli refresh bob >/dev/null
  cli diff bob --json >"$D/json"
  "$PYTHON" -c 'import json,sys; p=json.load(open(sys.argv[1])); assert p["base"]==int(sys.argv[2]) and p["clean"] and p["files"]==[]' "$D/json" "$(cat ws/bob/.mochi/base)"
  cli diff bob >"$D/clean"
  [ ! -s "$D/clean" ] || fail 'clean workspace printed differences'
  printf 'picked bob\n' >ws/bob/a.txt
  state bob >"$D/before-conflicted"
  cli diff bob >"$D/diff"
  grep -q '^-alice side$' "$D/diff" && grep -q '^+picked bob$' "$D/diff" || fail 'conflicted baseline diff lost side'
  state bob >"$D/after-conflicted"
  cmp "$D/before-conflicted" "$D/after-conflicted" || fail 'conflicted diff changed the store or workspace'
  set +e
  cli diff >"$D/out" 2>"$D/err"
  code=$?
  set -e
  [ "$code" = 2 ] && grep -q '^usage: mochi diff' "$D/err" || fail 'missing workspace has no concise usage'
  if [ -n "$PID" ]; then kill "$PID"; wait "$PID" 2>/dev/null || :; PID=; fi
  echo "workspace diff $mode: PASS"
done
