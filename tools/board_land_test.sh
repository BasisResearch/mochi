#!/bin/sh
# End-to-end check of C15d (spec/Mochi/Fields/Board.lean; Cli.lean fieldStatus,
# withFields; Main.lean typedFollowUp) on a local mochid: coord/tasks.json is
# merged per task and field.
#
#   * two agents add a task at the same place (a line conflict): the reply says the
#     board merges cleanly by field and --json carries the merge (both tasks, main's
#     first, in the board's format). The client's follow-up then resolves it if the
#     retried reply carries the field report (C15c-R2); until then it is left open.
#   * two appends to one task's detail (C15d-D1 (B)): merged as base + main's + the
#     workspace's addition;
#   * the same field of one task changed on both sides (not two appends): a field
#     conflict naming the task and field, left open;
#   * edits to different tasks that lines already merge: clean, no field lines.
#
# Usage: tools/board_land_test.sh (after `lake build mochi mochid`).
set -e
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
T=$(mktemp -d)
PID=; trap '[ -n "$PID" ] && kill $PID; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
PORT=$((20000 + $$ % 20000)); URL=http://127.0.0.1:$PORT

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

serve() {
  [ -n "$PID" ] && kill $PID && wait $PID 2>/dev/null || true
  PORT=$((PORT + 1)); URL=http://127.0.0.1:$PORT
  rm -rf "$T/$1"; mkdir -p "$T/$1/S" "$T/$1/C" "$T/$1/src/coord"; cd "$T/$1"
  board src/coord/tasks.json
  (cd S && $M init >/dev/null && $M snapshot --agent setup ../src >/dev/null)
  python3 "$R/tools/remote/inetd.py" "$B/mochid" "$T/$1/S" $PORT > inetd.log 2>&1 & PID=$!
  for i in $(seq 100); do grep -q ready inetd.log 2>/dev/null && break; sleep 0.1; done
  cd C
  $M workspace new one --base 1 --remote $URL >/dev/null
  $M workspace new two --base 1 --remote $URL >/dev/null
}
mainshow() { out=$(cd ../S && $M show "$1" 2>&1); }
run() { set +e; out=$("$@" --remote $URL 2>&1); rc=$?; set -e; }
# open flag lines only (C31-G10's closing line "nothing open: N resolved flag(s) hidden" is not an item)
open_items() { $M conflicts --remote $URL 2>&1 | grep -c "; open$" || true; }

# ---- two new tasks at the same place ----
serve twonew
board ws/one/coord/tasks.json "$NEWM"
board ws/two/coord/tasks.json "$NEWN"
run $M land one; [ "$rc" = 0 ] || fail "one: exit $rc: $out"
board "$T/want.json" "$NEWM" "$NEWN"
run $M land two
has "$out" 'flags: conflicted'
has "$out" 'field merge: coord/tasks.json merges cleanly by field'
if [ "$rc" = 0 ]; then
  [ "$(open_items)" = 0 ] || fail "twonew: resolved but items open"
  mainshow coord/tasks.json; [ "$out" = "$(cat "$T/want.json")" ] || fail "twonew: main's board is not the field merge: $out"
  echo "twonew: resolved by the reply route"
else
  [ "$rc" = 3 ] || fail "twonew: exit $rc: $out"
  echo "twonew: left open (the reply route waits for C15c-R2)"
fi

# ---- the same, with --json: field_merged is the merge ----
serve twonewjson
board ws/one/coord/tasks.json "$NEWM"
board ws/two/coord/tasks.json "$NEWN"
run $M land one
run $M land two --json
[ "$rc" = 3 ] || fail "twonewjson: exit $rc"
printf '%s' "$out" | python3 -c "
import json, sys
j = json.loads(sys.stdin.read())
ms = [m for m in j['field_merged'] if m['path'] == 'coord/tasks.json']
assert len(ms) == 1, j['field_merged']
assert ms[0]['text'] == open('$T/want.json').read(), ms[0]['text']
assert j['field_conflicts'] == [] and j['field_unparsed'] == [], j
" || fail "twonewjson: field_merged is not the merge: $out"

# ---- two appends to one task's detail (C15d-D1 (B)): merged, main's first ----
serve appends
board ws/one/coord/tasks.json 'd[1]["detail"] += " | one: done \"x\""'
board ws/two/coord/tasks.json 'd[1]["detail"] += " | two: café"'
run $M land one
board "$T/want2.json" 'd[1]["detail"] += " | one: done \"x\" | two: café"'
run $M land two --json
[ "$rc" = 3 ] || fail "appends: exit $rc"
printf '%s' "$out" | python3 -c "
import json, sys
j = json.loads(sys.stdin.read())
ms = [m for m in j['field_merged'] if m['path'] == 'coord/tasks.json']
assert len(ms) == 1 and ms[0]['text'] == open('$T/want2.json').read(), j['field_merged']
assert j['field_conflicts'] == [], j['field_conflicts']
" || fail "appends: field_merged is not base + one's + two's: $out"

# ---- the same field on both sides: a conflict on that field ----
serve samefield
board ws/one/coord/tasks.json 'd[1]["state"] = "active"'
board ws/two/coord/tasks.json 'd[1]["state"] = "done"'
run $M land one
run $M land two
[ "$rc" = 3 ] || fail "samefield: exit $rc: $out"
has "$out" 'field conflict: coord/tasks.json task "B" field "state" (changed on both sides)'
[ "$(open_items)" != 0 ] || fail "samefield: nothing open"

# ---- main's board without its final newline (change 260 on production): still typed ----
serve nonl
board ws/one/coord/tasks.json "$NEWM"
printf '%s' "$(cat ws/one/coord/tasks.json)" > ws/one/coord/tasks.json.t && mv ws/one/coord/tasks.json.t ws/one/coord/tasks.json
tail -c 1 ws/one/coord/tasks.json | od -c | grep -q '\\n' && fail "nonl: newline still there"
board ws/two/coord/tasks.json "$NEWN"
run $M land one; [ "$rc" = 0 ] || fail "nonl one: exit $rc: $out"
run $M land two
printf '%s\n' "$out" | grep -q 'did not parse' && fail "nonl: board declined: $out"
has "$out" 'field merge: coord/tasks.json merges cleanly by field'

# ---- different tasks, lines merge already: clean ----
serve apart
board ws/one/coord/tasks.json 'd[0]["title"] = "a2"'
board ws/two/coord/tasks.json 'd[2]["title"] = "c2"'
run $M land one
run $M land two
[ "$rc" = 0 ] || fail "apart: exit $rc: $out"
has "$out" 'flags: clean'
printf '%s\n' "$out" | grep -q 'field\|did not parse' && fail "apart: unexpected field lines: $out"
echo "board typed merge: ok"
