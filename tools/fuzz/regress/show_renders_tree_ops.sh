#!/bin/sh
# The same checked change must render content, path and mode operations.
. "$(dirname "$0")/../checked_store.sh"
set -eu
R=$(cd "$(dirname "$0")/../../.." && pwd); B=$R/spec/.lake/build/bin
T=$(mktemp -d); Q=
cleanup() { [ -n "$Q" ] && kill "$Q" 2>/dev/null; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "FAIL: $1"; exit 1; }
export MOCHI_DISK_FLOOR=0

mkdir -p "$T/src"; printf 'a\n' > "$T/src/a.txt"
mkdir "$T/S"; cd "$T/S"
checked_store "$B/mochi" . "$T/src" || exit 2
echo tok > "$T/token"; MOCHI_TOKEN=tok; export MOCHI_TOKEN
PORT=$((34000 + $$ % 9000)); URL=http://127.0.0.1:$PORT
("$B/mochid" serve --port $PORT --token-file "$T/token") > "$T/s.log" 2>&1 &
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
[ "$modes" = 2 ] || fail "bytes and modes must land in one revision"

# 1. the mode change says what it did
"$B/mochi" show "$modes" --remote "$URL" > "$T/m.txt" 2>&1
grep -q 'mode: +x t.sh' "$T/m.txt" || fail "the mode change does not say the bit was set: $(cat "$T/m.txt")"
grep -q 'symlink: link.txt -> a.txt' "$T/m.txt" ||
  fail "the mode change does not name the symlink and its target: $(cat "$T/m.txt")"

# 2. and its JSON carries the same lines
"$B/mochi" show "$modes" --json --remote "$URL" > "$T/m.json" 2>&1
grep -q '"ops":\[' "$T/m.json" || fail "the JSON has no ops array: $(cat "$T/m.json")"
grep -q '"text":"mode: +x t.sh"' "$T/m.json" || fail "the JSON op text is missing: $(cat "$T/m.json")"

awk '/^--- \(tree\)$/ { getline nxt; if (nxt == "" || nxt ~ /^--- /) exit 1 }' "$T/m.txt" ||
  fail "the tree edit has no operations"
grep -q '^+edited$' "$T/m.txt" || fail "the ordinary change lost its inserted line: $(cat "$T/m.txt")"
grep -q '^-a$' "$T/m.txt" || fail "the ordinary change lost its deleted line: $(cat "$T/m.txt")"
grep -q 'add: b.txt' "$T/m.txt" || fail "the ordinary change does not name the file it added: $(cat "$T/m.txt")"

echo PASS
