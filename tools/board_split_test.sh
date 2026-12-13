#!/bin/sh
# The board as one file per item (tools/board.py): the migration is lossless and
# idempotent, the assembled board is the board every reader already had, the
# order survives, and `check` catches what a landing cannot.
#
# With ~/.claude/skills/verified-fleet/render_map.py (or RENDER_MAP=path), it
# also renders the board twice -- once from the original file, once after
# split + assemble -- and the two pages must be the same bytes.
#
# Usage: tools/board_split_test.sh [BOARD]      (default: coord/tasks.json, or
#        the assembled coord/tasks/ when the single file is already gone)
set -e
export PYTHONDONTWRITEBYTECODE=1   # no .pyc in the tree: Mochi would land it
R=$(cd "$(dirname "$0")/.." && pwd)
B=${1:-}
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
py() { python3 "$R/tools/board.py" "$@"; }

if [ -z "$B" ]; then
  if [ -f "$R/coord/tasks.json" ]; then B=$R/coord/tasks.json
  elif [ -d "$R/coord/tasks" ]; then py assemble "$R/coord/tasks" "$T/from-items.json"; B=$T/from-items.json
  else fail "no board: neither coord/tasks.json nor coord/tasks/"
  fi
fi
cp "$B" "$T/board.json"

# ---- lossless: split then assemble is the same bytes ----
py split "$T/board.json" "$T/items" > /dev/null
py check "$T/items" > /dev/null || fail "check on the migrated board"
py assemble "$T/items" "$T/asm.json"
cmp -s "$T/board.json" "$T/asm.json" || fail "assemble is not the board it was split from"
n=$(py ids "$T/items" | wc -l | tr -d ' ')
echo "lossless: $n item(s), assembled byte for byte"

# ---- idempotent: splitting the assembled board rewrites the same files ----
cp -r "$T/items" "$T/items0"
py split "$T/asm.json" "$T/items" > /dev/null
diff -r "$T/items0" "$T/items" > /dev/null || fail "split is not idempotent"
echo "idempotent: ok"

# ---- the order survives, and an item file is one task in the board's layout ----
python3 - "$R/tools" "$T/board.json" "$T/items" <<'PY' || fail "order or layout"
import json, os, sys
sys.path.insert(0, sys.argv[1])
board, d = json.load(open(sys.argv[2], encoding="utf-8")), sys.argv[3]
want = [t["id"] for t in board]
got = [t["id"] for t in __import__("board").load(d)]
assert want == got, "order: %r != %r" % (want[:5], got[:5])
one = json.load(open(os.path.join(d, want[0] + ".json"), encoding="utf-8"))
assert isinstance(one, list) and len(one) == 1 and one[0]["id"] == want[0], one
PY
echo "order: kept; each file is a one-task board"

# ---- a new item lands where its ord says, with no shared file to edit ----
python3 - "$R/tools" "$T/items" <<'PY' || fail "new item"
import json, os, sys
sys.path.insert(0, sys.argv[1])
d = sys.argv[2]
b = __import__("board")
items = b.load(d)
first, second = items[0], items[1]
mid = (first["ord"] + second["ord"]) // 2
new = {"group": first.get("group", "G"), "id": "ZZ-NEW", "title": "new", "state": "todo",
       "dep": [], "crit": False, "detail": "", "ord": mid}
open(os.path.join(d, "ZZ-NEW.json"), "w", encoding="utf-8").write(b.item_bytes(new))
ids = [t["id"] for t in b.load(d)]
assert ids[1] == "ZZ-NEW", ids[:4]
os.remove(os.path.join(d, "ZZ-NEW.json"))
PY
echo "new item: placed by ord, no shared file"

# ---- check catches what a landing cannot ----
bad() { # bad NAME statements...: the directory after the damage must fail check
  rm -rf "$T/bad"; cp -r "$T/items" "$T/bad"
  n=$1; shift
  python3 - "$R/tools" "$T/bad" "$@" <<'PY'
import json, os, sys
sys.path.insert(0, sys.argv[1])
d = sys.argv[2]
b = __import__("board")
for s in sys.argv[3:]: exec(s)
PY
  if py check "$T/bad" > "$T/out" 2>&1; then fail "$n: check passed"; fi
  grep -q . "$T/out" || fail "$n: check said nothing"
}
first=$(py ids "$T/items" | head -1)
bad "a file whose name is not its id" \
  "os.rename(os.path.join(d, '$first.json'), os.path.join(d, 'WRONG.json'))"
bad "the same id in two files" \
  "import shutil; shutil.copy(os.path.join(d, '$first.json'), os.path.join(d, 'COPY.json'))"
bad "a file in another layout" \
  "t = b.read_item(os.path.join(d, '$first.json')); open(os.path.join(d, '$first.json'), 'w').write(json.dumps([t]))"
bad "two tasks in one file" \
  "t = b.read_item(os.path.join(d, '$first.json')); open(os.path.join(d, '$first.json'), 'w').write(b.item_bytes(t)[:-2] + ',' + b.item_bytes(t)[1:])"
echo "check: catches a wrong name, a repeated id, another layout, two tasks in a file"

# ---- an item written with no ord goes last, and nothing else breaks ----
# (an agent adding an item will forget `ord`; one did on 2026-12-13. That must
# cost the item its place in the order, not cost everyone else the board.)
rm -rf "$T/noord"; cp -r "$T/items" "$T/noord"
python3 - "$R/tools" "$T/noord" "$first" <<'PYNO' || fail "no ord: could not write the item"
import os, sys
sys.path.insert(0, sys.argv[1])
d, first = sys.argv[2], sys.argv[3]
b = __import__("board")
t = b.read_item(os.path.join(d, first + ".json"))
t.pop(b.ORD)
open(os.path.join(d, first + ".json"), "w").write(b.item_bytes(t))
PYNO
py check "$T/noord" > "$T/noord.out" 2>&1 || fail "no ord: check failed: $(cat "$T/noord.out")"
grep -q "note: $first: no 'ord'" "$T/noord.out" || fail "no ord: check said nothing: $(cat "$T/noord.out")"
py assemble "$T/noord" "$T/noord.json" || fail "no ord: the board does not assemble"
python3 - "$T/noord.json" "$first" <<'PYNO' || fail "no ord: the item is not last"
import json, sys
t = json.load(open(sys.argv[1], encoding="utf-8"))
assert t[-1]["id"] == sys.argv[2], "last is %r" % t[-1]["id"]
assert len(t) == len({x["id"] for x in t}), "ids repeated"
PYNO
echo "no ord: the item goes last, check notes it, the board still assembles"

# ---- the rendered board does not change ----
RM=${RENDER_MAP:-$HOME/.claude/skills/verified-fleet/render_map.py}
[ -f "$RM" ] || RM=$HOME/.local/share/skills/verified-fleet/render_map.py
if [ -f "$RM" ]; then
  # the renderer wants every item to have the keys it prints; fill them in both runs
  python3 - "$T/board.json" "$T/r.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding="utf-8"))
for t in d:
    t.setdefault("owner", "")
open(sys.argv[2], "w", encoding="utf-8").write(json.dumps(d, indent=1, ensure_ascii=False) + "\n")
PY
  py split "$T/r.json" "$T/ritems" > /dev/null
  py assemble "$T/ritems" "$T/r-asm.json"
  cmp -s "$T/r.json" "$T/r-asm.json" || fail "render: assemble differs"
  mkdir -p "$T/hist"
  # the dashboard's numbers are generated (coord/metrics.json); the page does not
  # need real ones, and the test must not depend on a generated file
  [ -f "$R/coord/metrics.json" ] && cp "$R/coord/metrics.json" "$T/metrics.json" || echo "{}" > "$T/metrics.json"
  (cd "$R/coord" && python3 "$RM" map-data.js "$T/r.json" "$T/old.html" "$T/metrics.json" ../facts.md "$T/hist" > /dev/null)
  (cd "$R/coord" && python3 "$RM" map-data.js "$T/r-asm.json" "$T/new.html" "$T/metrics.json" ../facts.md "$T/hist" > /dev/null)
  cmp -s "$T/old.html" "$T/new.html" || fail "the rendered board changed"
  echo "rendered board: identical ($(wc -c < "$T/new.html" | tr -d ' ') bytes)"
else
  echo "rendered board: skipped (no render_map.py; set RENDER_MAP)"
fi

echo "board split: ok"
