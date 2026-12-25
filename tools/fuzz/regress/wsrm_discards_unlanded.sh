#!/bin/sh
# C27-R-wsrm-unlanded: default rm must refuse, list every unlanded path,
# and leave workspace bytes, store frames and workspace_rm events untouched.
# The explicit gc-compatible flag admits deletion. Both local readers and
# both daemon readers exercise the same CLI, including saved remotes and cwd.
set -eu
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}; D=${2:-$B/mochid}
T=$(mktemp -d); SPID=
cleanup() { if [ -n "$SPID" ]; then kill "$SPID" 2>/dev/null || :; wait "$SPID" 2>/dev/null || :; fi; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "FAIL: $*"; exit 1; }
export MOCHI_DISK_FLOOR=0 MOCHI_TOKEN=tok MOCHI_CACHE="$T/cache"
# MOCHI_AUTOMATION with them: `mochi-suite-check` sets it for its own checkout, an
# automation `workspace rm` is the case this gate distinguishes from the default one,
# and inherited it made this read as failing on the box for every revision 2130-2136.
unset MOCHI_REMOTE MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT MOCHI_AUTOMATION
mkdir -p "$T/L/src" "$T/S/src" "$T/A"
for s in L S; do
  printf 'base\n' > "$T/$s/src/g.txt"
  printf 'delete me\n' > "$T/$s/src/gone.txt"
  : > "$T/$s/src/empty.txt"
  printf '\000base\377' > "$T/$s/src/binary.dat"
  (cd "$T/$s" && "$M" init >/dev/null && "$M" snapshot --agent setup src >/dev/null) || fail seed
 done
printf 'tok\n' > "$T/token"
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$B/../../../../tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
runM() {
  (cd "$ROOT" && if [ "$kind" = remote ]; then "$M" "$@" "$reader" --remote "$URL"; else "$M" "$@" "$reader"; fi)
}
store_stamp() { cksum "$STORE/.mochi/objects" "$STORE/.mochi/log" "$STORE/.mochi/events.jsonl"; }
ws_stamp() { find "$ROOT/ws/rmme" -type f -exec cksum '{}' + | LC_ALL=C sort; }
for kind in local remote; do
  for reader in --no-mapped --mapped; do
    if [ "$kind" = remote ]; then
      ROOT=$T/A; STORE=$T/S
      if [ "$reader" = --mapped ]; then mode=--mapped; else mode=--no-mapped; fi
      (cd "$STORE" && exec "$D" serve "$mode" --port "$PORT" --token-file "$T/token") > "$T/serve.log" 2>&1 & SPID=$!
      i=0
      until curl -fsS -o /dev/null "$URL/api" 2>/dev/null; do
        i=$((i+1)); [ "$i" -lt 200 ] || { cat "$T/serve.log"; fail daemon; }; sleep 0.05
      done
    else ROOT=$T/L; STORE=$T/L
    fi
    runM workspace new rmme --base 1 >/dev/null || fail "$kind $reader workspace"
    printf 'RM-KEEP-ME\n' > "$ROOT/ws/rmme/g.txt"
    printf 'new\n' > "$ROOT/ws/rmme/added space.txt"
    : > "$ROOT/ws/rmme/added-empty.txt"
    printf '\000edited\377' > "$ROOT/ws/rmme/binary.dat"
    rm "$ROOT/ws/rmme/gone.txt" "$ROOT/ws/rmme/empty.txt"
    before=$(ws_stamp); frames=$(store_stamp)
    rc=0; runM workspace rm rmme > "$T/rm.out" 2>&1 || rc=$?
    if [ "$rc" = 0 ] || [ ! -d "$ROOT/ws/rmme" ]; then
      cat "$T/rm.out"; echo "REPRODUCED: $kind $reader default rm discarded unlanded edits (exit $rc)"; exit 1
    fi
    [ "$rc" = 1 ] || fail "refusal exit $rc"
    [ "$before" = "$(ws_stamp)" ] || fail "refusal changed workspace bytes"
    [ "$frames" = "$(store_stamp)" ] || fail "refusal appended store or workspace_rm event"
    for p in g.txt 'added space.txt' added-empty.txt binary.dat gone.txt empty.txt --discard-unlanded; do
      grep -F -- "$p" "$T/rm.out" >/dev/null || fail "refusal omitted $p"
    done
    # The same refusal in JSON is a single well-formed structured error.
    rc=0; runM workspace rm rmme --json > "$T/json.out" 2> "$T/json.err" || rc=$?
    [ "$rc" = 1 ] && [ ! -s "$T/json.err" ] || fail "JSON refusal"
    grep -q '^{"ok":false,"error":.*"exit":1}$' "$T/json.out" || fail "JSON error format"
    [ "$before" = "$(ws_stamp)" ] && [ "$frames" = "$(store_stamp)" ] || fail "JSON refusal changed files"
    # Explicit removal works from inside the workspace; the saved remote is
    # discovered without --remote. This also checks pre-run cwd normalization.
    (cd "$ROOT/ws/rmme" && "$M" workspace rm rmme --discard-unlanded "$reader" >/dev/null) || fail "explicit discard from workspace"
    [ ! -e "$ROOT/ws/rmme" ] || fail "explicit discard kept workspace"
    # Removing a byte-identical checkout needs no flag (.mochi metadata ignored).
    runM workspace new clean --base 1 >/dev/null || fail clean
    printf 'metadata\n' > "$ROOT/ws/clean/.mochi/local-note"
    runM workspace rm clean >/dev/null || fail "clean refusal"
    [ ! -e "$ROOT/ws/clean" ] || fail "clean workspace survived"
    # Unknown/corrupt base cannot accidentally authorize deletion.
    runM workspace new corrupt --base 1 >/dev/null || fail corrupt
    printf 'not-a-base\n' > "$ROOT/ws/corrupt/.mochi/base"
    rc=0; runM workspace rm corrupt > "$T/corrupt.out" 2>&1 || rc=$?
    [ "$rc" = 1 ] && [ -f "$ROOT/ws/corrupt/g.txt" ] || fail "unknown base was not protected"
    runM workspace rm corrupt --discard-unlanded >/dev/null || fail "explicit discard corrupt base"
    # gc must pass its own opt-in through the newly guarded rm command.
    runM workspace new garbage --base 1 >/dev/null || fail gc
    printf 'unlanded\n' > "$ROOT/ws/garbage/g.txt"
    runM workspace gc --idle 0 --grace 0 --discard-unlanded > "$T/gc.out" || fail gc
    [ ! -e "$ROOT/ws/garbage" ] || fail "gc did not forward --discard-unlanded"
    echo "PASS workspace rm: $kind $reader (refusal, JSON, paths, byte preservation, explicit discard, clean, unknown base, gc)"
    if [ -n "$SPID" ]; then kill "$SPID"; wait "$SPID" 2>/dev/null || :; SPID=; fi
  done
done
