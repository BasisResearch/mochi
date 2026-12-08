#!/bin/sh
# End-to-end test of `cove-link` L2 (the Claude Code adapter): typed send,
# the UserPromptSubmit commit point, expiry, blocking a failed message once,
# dedup of retried sends, Kiran's own prompts, and concurrent hooks.
# Usage: tools/cove_link_test.sh [path/to/cove-link]
set -eu
BIN=${1:-spec/.lake/build/bin/cove-link}
export KITTY_COVE_DIR=$(mktemp -d)
trap 'rm -rf "$KITTY_COVE_DIR"' EXIT
S=cove-123
fail() { echo "FAIL: $*"; exit 1; }
eq() { [ "$1" = "$2" ] || fail "$3: got '$1', want '$2'"; }
hook() { printf '%s' "$2" | COVE_SESSION=$S "$BIN" hook "$1"; }
prompt() { jq -cn --arg p "$1" '{hook_event_name:"UserPromptSubmit",prompt:$p,session_id:"x"}'; }

eq "$("$BIN" send $S "hello there")" "1 new" "first send"
eq "$("$BIN" send $S "hello there" --id 1)" "1 known" "retried send is deduplicated"
eq "$("$BIN" status $S 1)" "injected" "after send"
eq "$(hook UserPromptSubmit "$(prompt 'hello there
')")" "" "matching prompt is allowed"
eq "$("$BIN" status $S 1)" "submitted" "hook commits"
eq "$(hook UserPromptSubmit "$(prompt 'hello there')")" "" "same text again is Kiran's own"
eq "$("$BIN" status $S 1)" "submitted" "status is final"

eq "$("$BIN" send $S "late one")" "2 new" "second send"
eq "$("$BIN" expire $S 0)" "2" "expire marks it failed"
eq "$("$BIN" status $S 2)" "failed" "after expire"
out=$(hook UserPromptSubmit "$(prompt 'late one')")
echo "$out" | jq -e '.decision == "block"' >/dev/null || fail "failed message blocked: $out"
eq "$("$BIN" status $S 2)" "failed" "never submitted after failing"
eq "$(hook UserPromptSubmit "$(prompt 'late one')")" "" "blocked only once; later it is Kiran's own"
eq "$(hook UserPromptSubmit "$(prompt 'my own words')")" "" "unmatched prompt allowed"

eq "$("$BIN" send $S "race")" "3 new" "third send"
for i in 1 2 3 4 5 6 7 8; do hook UserPromptSubmit "$(prompt race)" >/dev/null & done; wait
n=$(jq -s '[.[] | select(.msg_id == 3 and .send == "submitted")] | length' "$KITTY_COVE_DIR/link/events/$S.jsonl")
eq "$n" "1" "concurrent hooks submit once"
jq -se '[.[].seq] == [range(length)]' "$KITTY_COVE_DIR/link/events/$S.jsonl" >/dev/null || fail "event seq not 0..n-1"

hook Stop '{"hook_event_name":"Stop","session_id":"x"}'
eq "$(tail -1 "$KITTY_COVE_DIR/link/events/$S.jsonl" | jq -r .kind)" "turn/completed" "typed Stop event"
eq "$(printf '{}' | COVE_SESSION=../x "$BIN" hook Stop; echo rc=$?)" "rc=0" "bad session: hook still allows"
"$BIN" send ../x hi 2>/dev/null && fail "bad session name accepted"
echo '[not json' > "$KITTY_COVE_DIR/link/msgs/$S.json"
"$BIN" status $S 1 2>/dev/null && fail "corrupt table read as empty"
echo "cove-link L2: all checks passed"
