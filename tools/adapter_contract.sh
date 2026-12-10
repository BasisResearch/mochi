#!/bin/sh
# Contract test for a harness adapter (docs/link-protocol.md §4), run against
# the INSTALLED harness: on every harness upgrade, and before an adapter change
# lands. It checks what the typed core relies on:
#   - the hooks fire, with the fields the mapping reads (SessionStart turns the
#     typed path on; UserPromptSubmit carries `prompt`; Stop arrives);
#   - a typed send is acknowledged (injected -> submitted at the commit point);
#   - a blocked prompt stays blocked (a failed message never reaches the model).
# A break is a failed test here, not a stuck agent. It spends one short
# model turn (haiku) for claude, a few short turns for codex and opencode.
# Usage: tools/adapter_contract.sh claude|codex|opencode [path/to/cove-link]
set -eu
H=${1:?usage: adapter_contract.sh claude|codex|opencode [cove-link]}
BIN=${2:-spec/.lake/build/bin/cove-link}
case "$BIN" in /*) ;; *) BIN=$(pwd)/$BIN;; esac
[ -x "$BIN" ] || { echo "adapter_contract: no cove-link at $BIN"; exit 2; }
case "$H" in
claude|codex|opencode) ;;
*) echo "adapter_contract: unknown harness $H"; exit 2;;
esac
fail() { echo "CONTRACT FAIL ($H $($H --version 2>/dev/null)): $*"; exit 1; }
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
[ "$H" = codex ] && exec sh "$(dirname "$0")/adapter_contract_codex.sh" "$BIN"
[ "$H" = opencode ] && exec sh "$(dirname "$0")/adapter_contract_opencode.sh" "$BIN"
export KITTY_COVE_DIR="$W/cove" COVE_SESSION=contract-$$
mkdir -p "$W/proj/.claude"
hooks=""
for e in SessionStart UserPromptSubmit Stop; do
  hooks="$hooks\"$e\":[{\"hooks\":[{\"type\":\"command\",\"command\":\"'$BIN' hook $e\"}]}],"
done
printf '{"hooks":{%s}}\n' "${hooks%,}" > "$W/proj/.claude/settings.json"
run() { (cd "$W/proj" && claude -p --setting-sources project --model haiku --tools "" -- "$1" 2>&1) || true; }
EV="$KITTY_COVE_DIR/link/events/$COVE_SESSION.jsonl"

# 1. a typed send: the probe must turn the typed path on before the prompt arrives,
#    so start one session first (SessionStart writes the probe).
out=$(run "Reply with the single word: ok")
[ -f "$EV" ] || fail "no hook fired (out: $out)"
jq -se 'any(.kind == "session/started")' "$EV" >/dev/null || fail "SessionStart did not fire"
jq -se 'any(.kind == "turn/completed")' "$EV" >/dev/null || fail "Stop did not fire"
jq -se 'any(.kind == "turn/started" and (.payload.prompt | type) == "string")' "$EV" >/dev/null \
  || fail "UserPromptSubmit has no string prompt"
[ "$("$BIN" probe "$COVE_SESSION")" = typed ] || fail "probe: $("$BIN" probe "$COVE_SESSION")"
id=$("$BIN" send "$COVE_SESSION" "Reply with the single word: yes" | cut -d' ' -f1)
run "Reply with the single word: yes" >/dev/null
[ "$("$BIN" status "$COVE_SESSION" "$id")" = submitted ] || fail "typed send not acknowledged"

# 2. a failed message is blocked and never reaches the model.
id=$("$BIN" send "$COVE_SESSION" "contract blocked prompt" | cut -d' ' -f1)
"$BIN" expire "$COVE_SESSION" 0 >/dev/null
n0=$(jq -s 'map(select(.kind == "turn/completed")) | length' "$EV")
run "contract blocked prompt" >/dev/null
jq -se "any(.msg_id == $id and .send == \"blocked\")" "$EV" >/dev/null || fail "failed message not blocked"
[ "$("$BIN" status "$COVE_SESSION" "$id")" = failed ] || fail "blocked message changed status"
n1=$(jq -s 'map(select(.kind == "turn/completed")) | length' "$EV")
[ "$n1" = "$n0" ] || fail "blocked prompt still ran a turn"
jq -se 'all(.kind != "adapter/degraded")' "$EV" >/dev/null || fail "adapter degraded: $(jq -s 'map(select(.kind=="adapter/degraded"))' "$EV")"
echo "adapter contract ($H $(claude --version)): passed"
