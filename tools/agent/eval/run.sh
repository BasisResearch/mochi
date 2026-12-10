#!/bin/sh
# One interactive Claude Code session on the eval task (setup.sh), arm before|after.
#   tools/agent/eval/run.sh before|after OUTDIR [MAXTOKENS]
# before: no skill, no hooks. after: the skill (as a plugin dir) and the hooks
# install.py writes (settings.json of a scratch HOME, passed with --settings).
# Never touches ~/.claude; never uses an API key (ANTHROPIC_API_KEY is unset).
# Prints meter.py's line. Needs tmux; `mochi` from this repository's build on PATH.
set -e
ARM=$1; OUT=$2; MAX=${3:-450000}
A=$(cd "$(dirname "$0")/.." && pwd)
BIN=$(cd "$A/../../spec" && pwd)/.lake/build/bin
export PATH="$BIN:$PATH"
rm -rf "$OUT"; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd -P)
WS=$(sh "$A/eval/setup.sh" "$OUT" | tail -1); WS=$(cd "$WS" && pwd -P)
FLAGS="--setting-sources project --strict-mcp-config --model opus --allowedTools Bash,Edit,Write,Read,Glob,Grep"
if [ "$ARM" = after ]; then
  python3 "$A/install.py" claude --home "$OUT/home" >/dev/null
  mkdir -p "$OUT/plugin/.claude-plugin" "$OUT/plugin/skills"
  echo '{"name":"mochi","version":"0.0.0","description":"Mochi skill"}' > "$OUT/plugin/.claude-plugin/plugin.json"
  cp -R "$OUT/home/.claude/skills/mochi" "$OUT/plugin/skills/"
  FLAGS="$FLAGS --settings $OUT/home/.claude/settings.json --plugin-dir $OUT/plugin"
fi
SID=$(python3 -c "import uuid; print(uuid.uuid4())")
CFG=${CLAUDE_CONFIG_DIR:-$HOME/.claude}
TR="$CFG/projects/$(printf '%s' "$WS" | sed 's#[^A-Za-z0-9]#-#g')/$SID.jsonl"
S=mochieval-$ARM-$$
tmux new-session -d -s "$S" -x 220 -y 50 -c "$WS"
cat > "$OUT/launch.sh" <<EOF
unset ANTHROPIC_API_KEY CLAUDECODE CLAUDE_CODE_CHILD_SESSION CLAUDE_CODE_MESSAGING_SOCKET CLAUDE_CODE_MESSAGING_TOKEN CLAUDE_CODE_SESSION_ID
export PATH='$PATH'
exec claude $FLAGS --session-id $SID
EOF
tmux send-keys -t "$S" "sh '$OUT/launch.sh'" Enter
# wait for the folder-trust prompt (accept it: the scratch directory is ours) or the input box
i=0; while [ $i -lt 60 ]; do
  sleep 1; i=$((i + 1)); pane=$(tmux capture-pane -t "$S" -p)
  if printf '%s' "$pane" | grep -q "trust this folder"; then tmux send-keys -t "$S" Down Enter; sleep 3; continue; fi
  printf '%s' "$pane" | grep -q "Claude Code v" && printf '%s' "$pane" | grep -q "^❯" && break
done
sleep 2
PROMPT='In this directory, add a function `slugify(text)` to textkit/_core.py: lowercase the text, replace each run of characters that are not letters or digits with a single "-", and strip "-" from both ends (so "Hello, World!" gives "hello-world"). Export it from textkit (the import line and __all__) and add a test to tests/test_core.py. Run the tests with `python3 -m unittest`. This project uses Mochi for version control (the `mochi` command), not git. When the work is done and the tests pass, land it as agent `dev`. Another agent works on the same package at the same time.'
tmux send-keys -t "$S" -l "$PROMPT"; sleep 1; tmux send-keys -t "$S" Enter
# wait: the turn ended (no change to the transcript for 45 s and the last message is an end_turn), or the cap
last=0; still=0; waited=0
while :; do
  sleep 15; waited=$((waited + 15))
  [ $waited -ge 2400 ] && { echo "40 min" >&2; break; }
  [ -f "$TR" ] || { [ $waited -ge 180 ] && { echo "no transcript at $TR" >&2; break; }; continue; }
  t=$(python3 "$A/eval/meter.py" "$TR" "$OUT/store" | python3 -c "import json,sys; print(json.load(sys.stdin)['tokens'])")
  [ "$t" -gt "$MAX" ] && { echo "cap reached: $t tokens" >&2; break; }
  sz=$(wc -c < "$TR")
  if [ "$sz" = "$last" ]; then still=$((still + 15)); else still=0; last=$sz; fi
  if [ $still -ge 45 ] && tail -5 "$TR" | grep -q '"stop_reason":"end_turn"'; then break; fi
  [ $still -ge 600 ] && { echo "idle 10 min" >&2; break; }
done
tmux capture-pane -t "$S" -p -S -2000 > "$OUT/pane.txt" || true
tmux send-keys -t "$S" "/exit" Enter; sleep 2; tmux kill-session -t "$S" 2>/dev/null || true
[ -f "$TR" ] || exit 1
cp "$TR" "$OUT/transcript.jsonl"
python3 "$A/eval/meter.py" "$OUT/transcript.jsonl" "$OUT/store" | tee "$OUT/meter.json"
