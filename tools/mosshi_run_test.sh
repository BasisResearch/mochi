#!/bin/sh
# End-to-end tests of pipe mode (`mosshi run HOST -- CMD`) on one machine:
# a test daemon on 127.0.0.1 with datagrams dropped and duplicated at LOSS%,
# `mosshi run` through linkd. Checks stdin, stdout and stderr apart, binary
# data, exit codes, a missing command and directory, a long command line,
# and that run exits by itself when the command ends.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
BIN=${COVE_LINK_BIN:-$ROOT/spec/.lake/build/bin/cove-link}
RUN=$ROOT/tools/mosshi/mosshi-run
HOST=lc-$$
export COVE_LINK_BIN=$BIN
LOSS=${LOSS:-10}
PORT=${PORT:-$((20000 + $$ % 20000))}
T=$(mktemp -d /tmp/lcrt.XXXXXX)
export COVE_LINK_DIR=$T/holders COVE_LINK_TEST=1 COVE_LINK_TEST_LOSS=$LOSS COVE_LINK_TEST_IDLE_MS=5000
export REAL_HOME=$HOME HOME=$T/home
mkdir -p "$HOME/.config/cove-remote" "$HOME/.local/bin"
printf '#!/bin/sh\nprintf "path-ok:%%s\\n" "${#1}"\n' > "$HOME/.local/bin/link-path-probe"
chmod +x "$HOME/.local/bin/link-path-probe"
echo "$HOST mosshi 127.0.0.1:$PORT" > "$HOME/.config/cove-remote/hosts"
fail=0
ok() { echo "ok: $1"; }
bad() { echo "FAIL: $1"; fail=1; }
cleanup() {
  kill "$daemon" 2>/dev/null
  pkill -f "cove-link linkd $HOST --port $PORT" 2>/dev/null
  rm -rf "$T"
}
# The daemon must not inherit the caller's PATH -- a session it starts has to run with
# the minimal environment a real login gets, not a developer's. "/usr/bin:/bin" was the
# right idea and the wrong constant: it names an FHS layout, and where there is not one
# it contains no `script` and no `curl`, so every session failed to start at all. Name
# what a session actually needs instead. (`sh` is what the wrapper execs, `script`
# allocates the PTY, `env` and `id` are cove-link's own, `python3` is the probe's.)
DPATH=$(python3 "$(dirname "$0")/search_path.py" sh env script id python3) || exit 1
PATH=$DPATH SHELL=/bin/sh "$BIN" daemon --bind 127.0.0.1 --port "$PORT" --allow-any >> "$T/daemon.log" 2>&1 &
daemon=$!
trap cleanup EXIT INT TERM
if ! "$BIN" reach --host "$HOST" --addr 127.0.0.1 --port "$PORT" --ms 3000; then
  cat "$T/daemon.log" >&2
  exit 1
fi
run() { timeout 60 "$BIN" mosshi run "$HOST" "$@"; }

# Catch unavailable Unix sockets before running the slower cases.
out=$(run -- 'echo ready' </dev/null)
[ "$out" = ready ] || exit 1

out=$(run -- 'echo hello; echo oops >&2' 2>"$T/err"); rc=$?
[ "$out" = hello ] && [ "$(cat "$T/err")" = oops ] && [ $rc = 0 ] && ok "stdout and stderr apart, exit 0" || bad "streams: out=[$out] err=[$(cat "$T/err")] rc=$rc"

run -- 'exit 7'; rc=$?
[ $rc = 7 ] && ok "exit code 7" || bad "exit code: $rc"

head -c 3000000 /dev/urandom > "$T/in.bin"
"$RUN" "$HOST" --pipe -t 60 -- cat < "$T/in.bin" > "$T/out.bin"; rc=$?
cmp -s "$T/in.bin" "$T/out.bin" && [ $rc = 0 ] && ok "3 MB binary stdin round trip at ${LOSS}% loss" || bad "binary round trip rc=$rc $(wc -c < "$T/out.bin")"

out=$(printf 'a\nb\nc\n' | run -- 'wc -l | tr -d " "');
[ "$out" = 3 ] && ok "stdin end closes the program's stdin" || bad "stdin eof: [$out]"

run -- 'no-such-command-xyz' 2>"$T/err"; rc=$?
[ $rc = 127 ] && ok "missing command: 127" || bad "missing command rc=$rc"

run --cwd /no/such/dir -- 'true' 2>"$T/err"; rc=$?
[ $rc = 127 ] && grep -q 'no/such/dir\|cove-link' "$T/err" && ok "missing directory: 127, says why" || bad "missing dir rc=$rc err=$(cat "$T/err")"

out=$(run --cwd /tmp -- 'pwd -P')
[ "$out" = "$(cd /tmp && pwd -P)" ] && ok "--cwd" || bad "cwd: [$out]"

long=$(python3 -c 'print("x"*65536)')
out=$(run -- "link-path-probe '$long'" </dev/null)
[ "$out" = path-ok:65536 ] && ok "pipe: 64 KiB argument and remote PATH" || bad "pipe long command: [$out]"

legacy=$(python3 -c 'print("x"*4600)')
out=$("$RUN" "$HOST" -t 15 -- "link-path-probe '$legacy'" </dev/null)
[ "$out" = path-ok:4600 ] && ok "mosshi-run PTY: 4,600-byte argument and remote PATH" || bad "PTY long command: [$out]"

timeout 45 "$BIN" attach --host "$HOST" --addr 127.0.0.1 --port "$PORT" \
  --predict off --create long-argv -- link-path-probe "$long" </dev/null >"$T/attach"
grep -q 'path-ok:65536' "$T/attach" && ok "attach: 64 KiB argument and remote PATH" || bad "attach long argument"

oversize=$(python3 -c 'print(chr(1)*24000)')
"$BIN" attach --host "$HOST" --addr 127.0.0.1 --port "$PORT" --create too-long \
  -- link-path-probe "$oversize" </dev/null >"$T/large.out" 2>"$T/large.err"; rc=$?
[ "$rc" = 2 ] && grep -q 'open request exceeds 131072 bytes' "$T/large.err" &&
  ok "oversized open fails locally" || bad "oversized open rc=$rc"

# A program that ends before the client's connection reaches its holder (the
# holder used to leave at once, taking the exit with it).
n=0; for i in $(seq 1 20); do run -- 'true' && n=$((n + 1)); done
[ $n = 20 ] && ok "20 instant commands, each gets its exit" || bad "instant commands: $n/20"

start=$(date +%s)
run -- 'sleep 1'
el=$(( $(date +%s) - start ))
[ $el -lt 5 ] && ok "run exits when the command ends (${el}s)" || bad "run took ${el}s"

[ -z "$(ls "$COVE_LINK_DIR" 2>/dev/null | grep '^run-')" ] && ok "no run sessions left behind" || { sleep 12; [ -z "$(ls "$COVE_LINK_DIR" | grep '^run-')" ] && ok "no run sessions left behind" || bad "left: $(cat "$COVE_LINK_DIR"/run-*/info.json)"; }

exit $fail
