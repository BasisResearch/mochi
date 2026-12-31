#!/bin/sh
# The task board under concurrent edits, on a local mochid: as one file (coord/tasks.json)
# and as one file per item (coord/tasks/<ID>.json, tools/board.py). In every case the second
# writer's landing is refused and kept as a private proposal, so main never holds a merge
# nobody looked at, and neither writer's edit is lost. Then:
#
#   * two tasks added at the same place, two appends to one task's detail, one field changed
#     on both sides: refresh stops, names the file, shows main's side and leaves the workspace
#     as it was. The reviewed board, holding both edits, then lands;
#   * edits to different tasks, or to different items' files (what froze the fleet on
#     2026-12-11): refresh carries both and the landing is clean.
#
# Usage: tools/board_land_test.sh (after `lake build mochi mochid`).
. "$(dirname "$0")/fuzz/checked_store.sh"
set -e
export PYTHONDONTWRITEBYTECODE=1   # no .pyc in the tree: Mochi would land it
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $CASE: $1"; exit 1; }
unset MOCHI_REMOTE

# board FILE [python statements on d]: write the board after the edits
board() {
  f=$1; shift
  python3 - "$f" "$@" <<'PY'
import json, sys
f = sys.argv[1]
d = [{"group": "G", "id": "A", "title": "a", "state": "todo", "dep": [], "crit": False, "detail": "a"},
     {"group": "G", "id": "B", "title": "b", "state": "todo", "dep": ["A"], "crit": False, "detail": "b"},
     {"group": "G", "id": "C", "title": "c", "state": "todo", "dep": [], "crit": True, "detail": "c"}]
for s in sys.argv[2:]: exec(s)
open(f, 'w').write(json.dumps(d, indent=1, ensure_ascii=False) + '\n')
PY
}
NEWM='d.append({"group": "G", "id": "M", "title": "m", "state": "todo", "dep": [], "crit": False, "detail": "from one"})'
NEWN='d.append({"group": "G", "id": "N", "title": "n", "state": "decide", "dep": ["C"], "crit": False, "detail": "from two"})'

# items DIR [python statements on d]: the same three tasks, one file each
items() {
  dir=$1; shift
  python3 - "$R/tools" "$dir" "$@" <<'PY'
import json, os, sys
sys.path.insert(0, sys.argv[1])
b = __import__("board")
dir = sys.argv[2]
d = [{"group": "G", "id": "A", "title": "a", "state": "todo", "dep": [], "crit": False, "detail": "a"},
     {"group": "G", "id": "B", "title": "b", "state": "todo", "dep": ["A"], "crit": False, "detail": "b"},
     {"group": "G", "id": "C", "title": "c", "state": "todo", "dep": [], "crit": True, "detail": "c"}]
for s in sys.argv[3:]: exec(s)
os.makedirs(dir, exist_ok=True)
for i, t in enumerate(d):
    t = dict(t); t["ord"] = (i + 1) * 10
    open(os.path.join(dir, t["id"] + ".json"), "w", encoding="utf-8").write(b.item_bytes(t))
PY
}

cd "$T"; mkdir -p src/coord G
board src/coord/tasks.json; items src/coord/tasks
checked_store "$M" G src

# start CASE: a copy of the store behind its own daemon, and workspaces one and two at its head
start() {
  CASE=$1; mkdir -p "$T/$1/S" "$T/$1/C"; cd "$T/$1"; cp -R ../G/.mochi S/.mochi
  PORT=$(python3 "$R/tools/remote/free_port.py")
  export MOCHI_REMOTE=http://127.0.0.1:$PORT
  (cd S && exec "$B/mochid" serve --port "$PORT") > d.log 2>&1 & PID=$!
  trap 'kill $PID 2>/dev/null' EXIT
  i=0; until grep -q 'ready on' d.log; do i=$((i + 1)); [ $i -lt 600 ] || fail "no daemon"; sleep .1; done
  cd C
  $M workspace new one --base head >/dev/null; $M workspace new two --base head >/dev/null
}
# main_is PATH FILE: main holds exactly FILE's bytes at PATH
main_is() { (cd ../S && unset MOCHI_REMOTE && $M show "$1") | cmp - "$2" || fail "main's $1 is not $2"; }
first() { $M land one >/dev/null || fail "the first landing"; main_is "$1" "ws/one/$1"; }

# overlap PATH: both wrote PATH. Refused, refresh stops with main's side, nothing moves.
# ./reviewed is the board somebody made from the two; it lands and is main's.
overlap() {
  first "$1"
  stale_proposal "$M" ../S two "$1" --json || fail "the overlapping landing"
  main_is "$1" "ws/one/$1"
  cp -R ws/two before; rc=0; $M refresh two --json > r.json || rc=$?
  [ "$rc" = 3 ] || fail "refresh: exit $rc: $(cat r.json)"
  python3 - "$1" <<'PY' || fail "refresh does not show main's side: $(cat r.json)"
import json, sys
j = json.load(open('r.json'))
assert j['conflicts'] == [sys.argv[1]], j
assert [(s['path'], s['workspace']) for s in j['sides']] == [(sys.argv[1], 'one')], j
PY
  diff -r before ws/two || fail "the refused refresh changed the workspace"
  main_is "$1" "ws/one/$1"
  $M workspace new reviewed --base head >/dev/null
  cp reviewed.json "ws/reviewed/$1"
  $M land reviewed | grep -q 'flags: clean' || fail "the reviewed board"
  main_is "$1" reviewed.json
}
# apart OURS MAINS: the two edits do not meet, so refresh carries ours over main's
apart() {
  first "$2"
  stale_proposal "$M" ../S two "$1" || fail "the stale landing"
  $M refresh two >/dev/null || fail "refresh of edits that do not meet"
  $M land two | grep -q 'flags: clean' || fail "the refreshed landing"
}

# ---- one file for the whole board ----
F=coord/tasks.json
twonew() {
  board ws/one/$F "$NEWM"; board ws/two/$F "$NEWN"; board reviewed.json "$NEWM" "$NEWN"; overlap $F
}
appends() {
  board ws/one/$F 'd[1]["detail"] += " | one: done \"x\""'
  board ws/two/$F 'd[1]["detail"] += " | two: café"'
  board reviewed.json 'd[1]["detail"] += " | one: done \"x\" | two: café"'; overlap $F
}
samefield() {
  board ws/one/$F 'd[1]["state"] = "active"'; board ws/two/$F 'd[1]["state"] = "done"'
  board reviewed.json 'd[1]["state"] = "done"'; overlap $F
}
# main's board without its final newline (change 260 on production)
nonl() {
  board full.json "$NEWM"; printf '%s' "$(cat full.json)" > ws/one/$F
  [ "$(tail -c 1 ws/one/$F)" = ']' ] || fail "the newline is still there"
  board ws/two/$F "$NEWN"; board reviewed.json "$NEWM" "$NEWN"; overlap $F
}
difftasks() {
  board ws/one/$F 'd[0]["title"] = "a2"'; board ws/two/$F 'd[2]["title"] = "c2"'
  board merged.json 'd[0]["title"] = "a2"' 'd[2]["title"] = "c2"'
  apart $F $F; main_is $F merged.json
}

# ---- one file per item ----
I=coord/tasks
diffitems() {
  items ws/one/$I 'd[0]["title"] = "a2"'; items ws/two/$I 'd[2]["title"] = "c2"'
  cp ws/two/$I/C.json c.json; apart $I/C.json $I/A.json
  main_is $I/A.json ws/one/$I/A.json; main_is $I/C.json c.json
}
newitems() {
  items ws/one/$I "$NEWM"; items ws/two/$I "$NEWN"
  cp ws/two/$I/N.json n.json; apart $I/N.json $I/M.json
  main_is $I/M.json ws/one/$I/M.json; main_is $I/N.json n.json
}
appenditem() {
  items ws/one/$I 'd[1]["detail"] += " | one: done \"x\""'
  items ws/two/$I 'd[1]["detail"] += " | two: café"'
  items want 'd[1]["detail"] += " | one: done \"x\" | two: café"'; cp want/B.json reviewed.json
  overlap $I/B.json
}
samefielditem() {
  items ws/one/$I 'd[1]["state"] = "active"'; items ws/two/$I 'd[1]["state"] = "done"'
  cp ws/two/$I/B.json reviewed.json; overlap $I/B.json
}

CASES="twonew appends samefield nonl difftasks diffitems newitems appenditem samefielditem"
for c in $CASES; do
  # A command of a `||` list runs without -e, so each case is a job and its status is read below.
  (set -e; start "$c"; "$c"; echo done > "$T/$c.ok") > "$T/$c.log" 2>&1 &
done
wait
CASE=board
for c in $CASES; do [ -f "$T/$c.ok" ] || { cat "$T/$c.log"; fail "$c"; }; done
echo "board, as one file and per item: both edits kept, nothing merged unseen: ok"
