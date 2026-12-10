#!/bin/sh
# The opencode half of tools/adapter_contract.sh (run it as `adapter_contract.sh opencode`).
# Against the installed opencode, on a server of its own (the account's
# credentials, a scratch Cove directory), with a small model (OC_CONTRACT_MODEL):
#   - `cove-link opencode start` makes a session on the account's server;
#   - a typed send is acknowledged by prompt_async's admission (`1 submitted`);
#   - a retry, and a retry after a lost acknowledgement, never send it twice
#     (the session holds exactly one message with that text);
#   - a send into a busy session is taken too;
#   - `cove-link watch` turns session events into typed events (turns, steps, tools);
#   - `opencode attach <url> --session <id>` (what the terminal runs) shows it.
# The scratch session and the test's server are removed at the end.
set -eu
BIN=$1
W=$(mktemp -d)
export KITTY_COVE_DIR="$W/cove" S=contract-opencode-$$
WP=
URL=
cleanup() {
  set +e
  [ -n "$WP" ] && { kill "$WP" 2>/dev/null; wait "$WP" 2>/dev/null; }
  "$BIN" opencode delete "$S" >/dev/null 2>&1 || true
  [ -n "$URL" ] && pkill -f "opencode serve --port ${URL##*:} " 2>/dev/null || true
  [ -n "${KEEP:-}" ] && cp "$EV" /private/tmp/claude-501/s/186273389017/scratchpad/oc-events.jsonl; rm -rf "$W"
}
trap cleanup EXIT
V=$(opencode --version 2>/dev/null)
fail() { echo "CONTRACT FAIL (opencode $V): $*"; exit 1; }
mkdir -p "$W/proj"
# The scratch project lets the agent run shell commands (the busy-session turn runs `sleep`).
printf '{"$schema":"https://opencode.ai/config.json","permission":{"bash":"allow"}}\n' > "$W/proj/opencode.json"
EV="$KITTY_COVE_DIR/link/events/$S.jsonl"
out=$("$BIN" opencode start "$S" "$W/proj")
case "$out" in "session "*) set -- $out; SID=$2; URL=$3;; *) fail "opencode start: $out";; esac
# A small model for the test's turns (the account's default may be a free tier
# with a usage limit): OC_CONTRACT_MODEL=provider/model, default anthropic/claude-haiku-5-5.
export COVE_OPENCODE_MODEL=${OC_CONTRACT_MODEL:-anthropic/claude-haiku-5-5}
"$BIN" watch "$S" >"$W/watch.log" 2>&1 &
WP=$!
sleep 1

P1="Reply with the single word: ok"
[ "$("$BIN" send "$S" "$P1")" = "1 submitted" ] || fail "typed send not acknowledged"
[ "$("$BIN" send "$S" "$P1" --id 1)" = "1 submitted" ] || fail "retry"
# A lost acknowledgement: the table still says injected, the session has it.
jq -c 'map(if .id==1 then .st="injected" else . end)' "$KITTY_COVE_DIR/link/msgs/$S.json" > "$W/t" && mv "$W/t" "$KITTY_COVE_DIR/link/msgs/$S.json"
[ "$("$BIN" send "$S" "$P1" --id 1)" = "1 submitted" ] || fail "recovery from the session"
# Into a busy session.
[ "$("$BIN" send "$S" "Run exactly this shell command: sleep 6 ; then reply done.")" = "2 submitted" ] || fail "second send"
sleep 2
[ "$("$BIN" send "$S" "Also reply with the word: hi")" = "3 submitted" ] || fail "send into a busy session"
for i in $(seq 1 90); do
  jq -se '[.[] | select(.kind == "turn/completed")] | length >= 1' "$EV" >/dev/null 2>&1 && break; sleep 1
done
sleep 2
n=$(curl -s "$URL/session/$SID/message" | python3 -c '
import json,sys
d=json.load(sys.stdin); d=d.get("data",d) if isinstance(d,dict) else d
print(sum(1 for m in d if m.get("info",{}).get("role")=="user" and any(p.get("text")==sys.argv[1] for p in m.get("parts",[]))))' "$P1")
[ "$n" = 1 ] || fail "message 1 reached the session $n times"
jq -se 'any(.kind == "turn/started") and any(.kind == "turn/completed") and any(.kind == "step/completed") and any(.kind == "item/completed")' "$EV" >/dev/null ||
  fail "typed events missing: $(jq -r .kind "$EV" | sort | uniq -c | tr '\n' ' ')"

# The TUI attached to the server shows the session.
(cd "$W/proj" && OC_SCREEN="$W/screen.txt" python3 - "$URL" "$SID" "$W/proj" <<'PY') || fail "opencode attach did not show the session: $(tail -c 600 "$W/screen.txt" 2>/dev/null)"
import pty,os,sys,time,select,re,fcntl,termios,struct
pid,fd=pty.fork()
if pid==0: os.execvp('opencode',['opencode','attach',sys.argv[1],'--session',sys.argv[2],'--dir',sys.argv[3]])
fcntl.ioctl(fd,termios.TIOCSWINSZ,struct.pack('HHHH',40,140,0,0))
buf=b''; end=time.time()+25
while time.time()<end:
    r,_,_=select.select([fd],[],[],0.2)
    if not r: continue
    try: d=os.read(fd,65536)
    except OSError: break
    buf+=d
    if b'\x1b[6n' in d: os.write(fd,b'\x1b[1;1R')
    t=re.sub(r'\s+',' ',re.sub(rb'\x1b\[[0-9;?<>=]*[a-zA-Z~]',b' ',buf).decode(errors='replace'))
    if any(x in t for x in ('Reply with the single word', 'Also reply with the word', 'sleep 6')): os.kill(pid,9); sys.exit(0)
os.kill(pid,9)
open(os.environ.get('OC_SCREEN','/dev/null'),'w').write(t[-3000:] if buf else '(no output)')
sys.exit(1)
PY
echo "adapter contract (opencode $V): passed"
