#!/bin/sh
# Check tools/agent/mochi_hook.py on real `mochi` output: the SessionStart
# context, and the PostToolUse report after land / refresh / resolve.
# Usage: tools/agent/hooks_test.sh (after `lake build mochi`).
set -e
H=$(cd "$(dirname "$0")" && pwd)/mochi_hook.py
M=$(cd "$(dirname "$0")/../../spec" && pwd)/.lake/build/bin/mochi
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
# the hook's additionalContext for event JSON $1
hook() { printf '%s' "$2" | python3 "$H" "$1" | python3 -c "import json,sys; t=sys.stdin.read(); print(json.loads(t)['hookSpecificOutput']['additionalContext'] if t.strip() else '')"; }
# a PostToolUse event for command $1 with stdout $2, in workspace $3
post() { python3 -c "import json,sys; print(json.dumps({'tool_name':'Bash','cwd':sys.argv[3],'tool_input':{'command':sys.argv[1]},'tool_response':{'stdout':sys.argv[2],'stderr':''}}))" "$1" "$2" "$3"; }

mkdir src; printf 'a\nb\nc\n' > src/f.txt; printf 'x\n' > src/g.txt
$M init >/dev/null; $M snapshot src >/dev/null
for w in a b c; do $M workspace new $w --base 1 >/dev/null; done
# outside a workspace: nothing
[ -z "$(hook session '{"cwd":"'"$T"'"}')" ] || fail "context outside a workspace"
out=$(hook session '{"cwd":"'"$T"'/ws/b"}'); has "$out" 'mochi land --intent "<what>" b'; has "$out" "mochi refresh b"
[ "$(printf '%s\n' "$out" | wc -l | tr -d ' ')" -le 6 ] || fail "session context is short"
out=$(MOCHI_CMD=../bin hook session '{"cwd":"'"$T"'/ws/b"}'); has "$out" "../bin/refresh b"
# a clean landing: nothing to add
printf 'a1\nb\nc\n' > ws/a/f.txt; o=$($M land a --json || true)
[ -z "$(hook post "$(post "mochi land a --json" "$o" "$T/ws/a")")" ] || fail "context after a clean landing"
# stale, not conflicted: the hunks and the refresh path
echo f.txt > ws/b/.mochi/reads; echo y > ws/b/g.txt; o=$($M land b --json || true)
out=$(hook post "$(post "cd .. && mochi land b --json" "$o" "$T/ws/b")")
has "$out" "flags stale"; has "$out" "+a1"; has "$out" "mochi refresh b"; has "$out" "mochi resolve L3 --workspace b"
o=$($M refresh b --json); out=$(hook post "$(post "mochi refresh b --json" "$o" "$T/ws/b")")
has "$out" "now on change"; has "$out" "resolve L3 --workspace b"
echo f.txt > ws/b/.mochi/reads; o=$($M resolve L3 --workspace b --json)
[ -z "$(hook post "$(post "mochi resolve L3 --workspace b --json" "$o" "$T/ws/b")")" ] || fail "context after a resolved flag"
# conflicted: both sides inline
printf 'a2\nb\nc\n' > ws/c/f.txt; echo f.txt > ws/c/.mochi/reads; o=$($M land c --json || true)
out=$(hook post "$(post "../bin/land" "$o" "$T/ws/c")")
has "$out" "conflict: your side -> change"; has "$out" "-a2"; has "$out" "+a1"; has "$out" "keep both sides"
# other commands: nothing
[ -z "$(hook post "$(post "ls" "$o" "$T/ws/c")")" ] || fail "context after ls"
echo "hooks: ok"
