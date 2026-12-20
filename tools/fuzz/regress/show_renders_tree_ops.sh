#!/bin/sh
# `mochi show` renders a change's tree ops, so a mode change never looks empty
# (C31-R-empty-duplicate-landing).
#
# A landing that changes a mode adds a second change carrying only tree ops. Neither
# renderer ever showed a tree edit's ops, and a tree edit has no ins or del, so that change
# printed as the bare line `--- (tree)` in text and as `"ins":[],"del":[]` in JSON --
# indistinguishable from an empty change. Two agents read the file-modes change as an empty
# duplicate of the landing because of it, which is what this item is.
#
# Checked here, against a scratch daemon:
#   1. the mode change says what it did: `mode: +x t.sh`, `symlink: link.txt -> a.txt`
#   2. its JSON carries the same lines under "ops"
#   3. no change renders a tree edit with nothing under it
#   4. an ordinary change still shows its line diffs, and now names what it created
# Usage: tools/fuzz/regress/show_renders_tree_ops.sh   (after `lake build mochi mochid`)
set -eu
R=$(cd "$(dirname "$0")/../../.." && pwd); B=$R/spec/.lake/build/bin
T=$(mktemp -d); Q=
cleanup() { [ -n "$Q" ] && kill "$Q" 2>/dev/null; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "FAIL: $1"; exit 1; }
export MOCHI_DISK_FLOOR=0

mkdir -p "$T/src"; printf 'a\n' > "$T/src/a.txt"
mkdir "$T/S"; cd "$T/S"
"$B/mochi" init >/dev/null
"$B/mochi" snapshot --agent s --intent base "$T/src" >/dev/null
echo tok > "$T/token"; MOCHI_TOKEN=tok; export MOCHI_TOKEN
PORT=$((34000 + $$ % 9000)); URL=http://127.0.0.1:$PORT
("$B/mochid" serve --port $PORT --token-file "$T/token" --hot) > "$T/s.log" 2>&1 &
Q=$!
i=0; while [ $i -lt 600 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.2; done
[ $i -lt 600 ] || fail "the scratch daemon never became ready"

"$B/mochi" workspace new w --base head --remote "$URL" >/dev/null || fail "workspace new"
printf 'edited\n' > ws/w/a.txt
printf 'new file\n' > ws/w/b.txt
printf '#!/bin/sh\necho hi\n' > ws/w/t.sh; chmod +x ws/w/t.sh
( cd ws/w && ln -s a.txt link.txt )
"$B/mochi" land --agent t --intent "a landing" w --remote "$URL" >/dev/null || fail "land"

modes=$("$B/mochi" log --remote "$URL" | head -1 | awk '{print $1}')
ord=$((modes - 1))

# 1. the mode change says what it did
"$B/mochi" show "$modes" --remote "$URL" > "$T/m.txt" 2>&1
grep -q 'mode: +x t.sh' "$T/m.txt" || fail "the mode change does not say the bit was set: $(cat "$T/m.txt")"
grep -q 'symlink: link.txt -> a.txt' "$T/m.txt" ||
  fail "the mode change does not name the symlink and its target: $(cat "$T/m.txt")"

# 2. and its JSON carries the same lines
"$B/mochi" show "$modes" --json --remote "$URL" > "$T/m.json" 2>&1
grep -q '"ops":\[' "$T/m.json" || fail "the JSON has no ops array: $(cat "$T/m.json")"
grep -q '"text":"mode: +x t.sh"' "$T/m.json" || fail "the JSON op text is missing: $(cat "$T/m.json")"

# 3. no change shows a tree edit with nothing under it
for c in "$ord" "$modes"; do
  "$B/mochi" show "$c" --remote "$URL" > "$T/c.txt" 2>&1
  awk '/^--- \(tree\)$/ { getline nxt; if (nxt == "" || nxt ~ /^--- /) exit 1 }' "$T/c.txt" ||
    fail "change $c renders a tree edit with nothing under it: $(cat "$T/c.txt")"
done

# 4. the ordinary change still shows its lines, and names what it created
"$B/mochi" show "$ord" --remote "$URL" > "$T/o.txt" 2>&1
grep -q '^+edited$' "$T/o.txt" || fail "the ordinary change lost its inserted line: $(cat "$T/o.txt")"
grep -q '^-a$' "$T/o.txt" || fail "the ordinary change lost its deleted line: $(cat "$T/o.txt")"
grep -q 'add: b.txt' "$T/o.txt" || fail "the ordinary change does not name the file it added: $(cat "$T/o.txt")"

echo PASS
