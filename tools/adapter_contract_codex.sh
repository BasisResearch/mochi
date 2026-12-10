#!/bin/sh
# The Codex half of tools/adapter_contract.sh (run it as `adapter_contract.sh codex`).
# Against the installed Codex and its app-server daemon (CODEX_HOME or ~/.codex):
#   - `cove-link codex start` makes a thread that `codex resume` opens (the TUI shows it);
#   - a typed send is acknowledged by the turn/start reply (`1 submitted`);
#   - a retry, and a retry after a lost acknowledgement, never start it twice
#     (the thread's history has exactly one user message with that clientId);
#   - a send into a busy thread is taken too;
#   - `cove-link watch` turns notifications into typed events (turns, usage).
# The scratch thread is deleted at the end.
set -eu
BIN=$1
W=$(mktemp -d)
export KITTY_COVE_DIR="$W/cove" S=contract-codex-$$
WP=
cleanup() { set +e; [ -n "$WP" ] && { kill "$WP" 2>/dev/null; wait "$WP" 2>/dev/null; }; "$BIN" codex delete "$S" >/dev/null 2>&1 || true; rm -rf "$W"; }
trap cleanup EXIT
V=$(codex --version 2>/dev/null)
fail() { echo "CONTRACT FAIL (codex $V): $*"; exit 1; }
mkdir -p "$W/proj"
EV="$KITTY_COVE_DIR/link/events/$S.jsonl"
out=$("$BIN" codex start "$S" "$W/proj")
case "$out" in "thread "*) T=${out#thread };; *) fail "codex start: $out";; esac
"$BIN" watch "$S" >"$W/watch.log" 2>&1 &
WP=$!
sleep 1

[ "$("$BIN" send "$S" "Reply with the single word: ok")" = "1 submitted" ] || fail "typed send not acknowledged"
[ "$("$BIN" send "$S" "Reply with the single word: ok" --id 1)" = "1 submitted" ] || fail "retry"
# A lost acknowledgement: the table still says injected, the thread has it.
jq -c 'map(if .id==1 then .st="injected" else . end)' "$KITTY_COVE_DIR/link/msgs/$S.json" > "$W/t" && mv "$W/t" "$KITTY_COVE_DIR/link/msgs/$S.json"
[ "$("$BIN" send "$S" "Reply with the single word: ok" --id 1)" = "1 submitted" ] || fail "recovery from the history"
# Into a busy thread: it joins the running turn.
[ "$("$BIN" send "$S" "Run exactly this shell command: sleep 6 ; then reply done.")" = "2 submitted" ] || fail "second send"
sleep 2
[ "$("$BIN" send "$S" "Also reply with the word: hi")" = "3 submitted" ] || fail "send into a busy thread"
for i in $(seq 1 60); do
  jq -se '[.[] | select(.kind == "turn/completed")] | length >= 2' "$EV" >/dev/null 2>&1 && break; sleep 1
done
sleep 2
n=$(jq -s '[.[] | select(.kind == "item/completed" and .payload.item.type == "userMessage" and .payload.item.clientId == "cove:'"$S"':1")] | length' "$EV")
[ "$n" = 1 ] || fail "message 1 reached the thread $n times"
jq -se 'any(.kind == "turn/started") and any(.kind == "turn/completed") and any(.kind == "usage/tokens")' "$EV" >/dev/null || fail "typed events missing: $(jq -r .kind "$EV" | sort | uniq -c | tr '\n' ' ')"

# The TUI resumes the thread (what the terminal runs): its name and history show.
(cd "$W/proj" && python3 - "$T" "cove $S" <<'PY') || fail "codex resume did not open the thread"
import pty,os,sys,time,select,re,fcntl,termios,struct
pid,fd=pty.fork()
if pid==0: os.execvp('codex',['codex','resume',sys.argv[1],'--no-alt-screen'])
fcntl.ioctl(fd,termios.TIOCSWINSZ,struct.pack('HHHH',40,120,0,0))
buf=b''; end=time.time()+20
while time.time()<end:
    r,_,_=select.select([fd],[],[],0.2)
    if not r: continue
    try: d=os.read(fd,65536)
    except OSError: break
    buf+=d
    if b'\x1b[6n' in d: os.write(fd,b'\x1b[1;1R')
    t=re.sub(r'\s+',' ',re.sub(rb'\x1b\[[0-9;?<>=]*[a-zA-Z~]',b' ',buf).decode(errors='replace'))
    if sys.argv[2] in t and 'Reply with the single word' in t: os.kill(pid,9); sys.exit(0)
os.kill(pid,9); sys.exit(1)
PY
echo "adapter contract (codex $V): passed"
