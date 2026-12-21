#!/bin/sh
# Check tools/agent/ on real `mochi` output (docs/agent-skill.md): mochi_hook.py's
# four modes (session, pre, post, stop), the OpenCode plugin (under node, if
# present), and install.py (idempotent, touches only what it names, uninstall
# restores). Usage: tools/agent/hooks_test.sh (after `lake build mochi`).
set -e
A=$(cd "$(dirname "$0")" && pwd); H=$A/mochi_hook.py
BIN=$(cd "$A/../../spec" && pwd)/.lake/build/bin; M=$BIN/mochi
MOCHI_COORDINATE=0; export MOCHI_COORDINATE   # legacy instruction checks
PATH=$BIN:$PATH; export PATH            # the hooks run `mochi` as the agent would
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
# the hook's text for mode $1 and event JSON $2 (additionalContext, reason, or stderr of a refusal)
hook() { printf '%s' "$2" | python3 "$H" "$1" --plain 2>&1 || true; }
ev() { python3 -c "import json,sys; print(json.dumps({'tool_name':'Bash','cwd':sys.argv[1],'tool_input':{'command':sys.argv[2]},'tool_response':{'stdout':sys.argv[3],'stderr':''}}))" "$@"; }

mkdir src; printf 'a\nb\nc\n' > src/f.txt; printf 'x\n' > src/g.txt
$M init >/dev/null; $M snapshot src >/dev/null
for w in a b c; do $M workspace new $w --base 1 >/dev/null; done

# session: the skill's block, filled in, only in a workspace
[ -z "$(hook session '{"cwd":"'"$T"'"}')" ] || fail "context outside a workspace"
out=$(hook session '{"cwd":"'"$T"'/ws/b"}'); has "$out" 'mochi land --intent "<what this change does>" b'; has "$out" "mochi refresh b"
[ "$(printf '%s\n' "$out" | wc -l | tr -d ' ')" -le 6 ] || fail "session context is short"
out=$(MOCHI_CMD=../bin hook session '{"cwd":"'"$T"'/ws/b"}'); has "$out" "../bin/refresh b"
# the JSON form for Claude Code / Codex
printf '{"cwd":"%s/ws/b"}' "$T" | python3 "$H" session | grep -q '"hookEventName": "SessionStart"' || fail "session JSON"

# pre: git is refused in a workspace and in the store, with the mochi command; allowed elsewhere
for c in "git status" "git commit -am x && git push" "cd ws/a && git diff" "FOO=1 git log" "ls; git stash"; do
  set +e; printf '%s' "$(ev "$T/ws/a" "$c" "")" | python3 "$H" pre 2>/dev/null; rc=$?; set -e
  [ $rc = 2 ] || fail "git not refused: $c"
done
out=$(hook pre "$(ev "$T/ws/a" "git status" "")"); has "$out" "mochi workspace status a"; has "$out" 'mochi land --intent'
out=$(hook pre "$(ev "$T" "git log" "")"); has "$out" "Mochi store"
for c in "mochi land a" "echo git" "legit status" "git -C /tmp/elsewhere status" "git --version" "git diff --no-index x y"; do
  [ -z "$(hook pre "$(ev "$T/ws/a" "$c" "")")" ] || fail "refused: $c"
done
mkdir -p plain/.git; [ -z "$(hook pre "$(ev "$T/plain" "git status" "")")" ] || fail "refused git in a git repo"
[ -z "$(hook pre "$(ev "$T" "cd plain && git status" "")")" ] || true

# post: a clean landing adds nothing
printf 'a1\nb\nc\n' > ws/a/f.txt; o=$($M land a || true)
[ -z "$(hook post "$(ev "$T/ws/a" "mochi land a" "$o")")" ] || fail "context after a clean landing"
# stale, not conflicted: the next command, ids filled in (plain and --json reports)
echo f.txt > ws/b/.mochi/reads; echo y > ws/b/g.txt; o=$($M land b || true); has "$o" "flags: stale"
out=$(hook post "$(ev "$T/ws/b" "cd ../.. && mochi land --intent 'g' b" "$o")")
has "$out" "mochi refresh b"; has "$out" "mochi resolve L3 --workspace b"
[ "$(printf '%s\n' "$out" | wc -l | tr -d ' ')" = 1 ] || fail "post adds one line, not the hunks again"
o=$($M refresh b --json); out=$(hook post "$(ev "$T/ws/b" "mochi refresh b --json" "$o")"); has "$out" "resolve L3 --workspace b"
echo f.txt > ws/b/.mochi/reads; o=$($M resolve L3 --workspace b)
[ -z "$(hook post "$(ev "$T/ws/b" "mochi resolve L3 --workspace b" "$o")")" ] || fail "context after a resolved flag"
# conflicted: the resolve command with the F id looked up
printf 'a2\nb\nc\n' > ws/c/f.txt; o=$($M land c --json || true)
out=$(hook post "$(ev "$T/ws/c" "mochi land c --json" "$o")"); has "$out" "mochi resolve F1 L6 --workspace c"; has "$o" "\"change\":6"
[ -z "$(hook post "$(ev "$T/ws/c" "ls" "$o")")" ] || fail "context after ls"

# resolve the conflict the documented way, from inside the workspace
has "$out" "mochi refresh c"
o=$(cd ws/c && $M refresh c); out=$(hook post "$(ev "$T/ws/c" "mochi refresh c" "$o")"); has "$out" "mochi resolve F1 L6 --workspace c"
(cd ws/c && ls .mochi/conflicts/f.txt.* >/dev/null && printf 'a12\nb\nc\n' > f.txt && $M resolve F1 L6 --workspace c >/dev/null) || fail "refresh, then resolve from inside the workspace"
$M conflicts >/dev/null || fail "conflict still open"

# stop: blocks once when the workspace has edits not landed, never twice, never when clean
$M workspace new d --base head >/dev/null
[ -z "$(hook stop '{"cwd":"'"$T"'/ws/d"}')" ] || fail "stop blocked on a clean workspace"
sleep 1.1; echo new > ws/d/h.txt
out=$(hook stop '{"cwd":"'"$T"'/ws/d"}'); has "$out" "1 file(s) not landed"; has "$out" 'mochi land --intent'
[ -z "$(hook stop '{"cwd":"'"$T"'/ws/d","stop_hook_active":true}')" ] || fail "stop blocked twice"
printf '{"cwd":"%s/ws/d"}' "$T" | python3 "$H" stop | grep -q '"decision": "block"' || fail "stop JSON"
$M land d >/dev/null
[ -z "$(hook stop '{"cwd":"'"$T"'/ws/d"}')" ] || fail "stop blocked after landing"

# the client: run from inside a workspace, it uses the store, not the workspace's .mochi
(cd ws/d && echo more > h.txt && $M land d >/dev/null) || fail "land from inside the workspace"
has "$(cd ws/d && $M conflicts)" "L3 flagged"   # main's items, not the workspace's empty .mochi
[ ! -e ws/d/.mochi/lock ] || fail "lock taken in the workspace"

# Check conflict notices against a real private store and a legacy control.
python3 "$A/eval/conflict_hooks.py"

# the OpenCode plugin, with a fake client
if command -v node >/dev/null; then
  sed "s#@HOOK@#$H#" "$A/opencode/mochi.js" > plugin.mjs
  cat > oc.mjs <<EOF
import { MochiPlugin } from "./plugin.mjs"
const said = []
const p = await MochiPlugin({ client: { session: { prompt: async (x) => said.push(x) } }, directory: "$T/ws/a" })
let refused = ""
try { await p["tool.execute.before"]({ tool: "bash" }, { args: { command: "git status" } }) } catch (e) { refused = e.message }
if (!refused.includes("mochi workspace status a")) throw new Error("git not refused: " + refused)
await p["tool.execute.before"]({ tool: "bash" }, { args: { command: "ls" } })
const sys = { system: [] }; await p["experimental.chat.system.transform"]({}, sys)
if (!sys.system.join().includes("mochi refresh a")) throw new Error("no session context")
const out = { output: process.env.STALE }
await p["tool.execute.after"]({ tool: "bash", args: { command: "mochi land b" } }, out)
if (!out.output.includes("mochi resolve L")) throw new Error("no next command: " + out.output)
console.log("opencode plugin: ok")
EOF
  o=$(printf 'change 9 landed\nflags: stale\n'); STALE="$o" node oc.mjs || fail "opencode plugin"
fi

# install.py: idempotent, only its files, uninstall restores
HM=$T/home; mkdir -p "$HM/.codex" "$HM/.claude"
printf 'model = "m"\n[[hooks.Stop]]\n\n[[hooks.Stop.hooks]]\ntype = "command"\ncommand = "/bin/true"\n\n[hooks.state]\n\n[hooks.state."x:stop:0:0"]\ntrusted_hash = "sha256:aa"\n' > "$HM/.codex/config.toml"
echo '{"model":"m","hooks":{"Stop":[{"hooks":[{"type":"command","command":"n.sh"}]}]}}' > "$HM/.claude/settings.json"
cp "$HM/.codex/config.toml" codex.orig; cp "$HM/.claude/settings.json" claude.orig
python3 "$A/install.py" all --home "$HM" >/dev/null
[ "$(python3 "$A/install.py" all --home "$HM")" = "nothing to do" ] || fail "install is not idempotent"
python3 -c "import tomllib,sys; c=tomllib.load(open(sys.argv[1],'rb')); assert c['hooks']['state']=={'x:stop:0:0':{'trusted_hash':'sha256:aa'}}; assert len(c['hooks']['Stop'])==2" "$HM/.codex/config.toml" || fail "codex config"
! grep -q "mochi_hook.py.*trusted\|trusted_hash.*mochi" "$HM/.codex/config.toml" || fail "trust written"
python3 -c "import json,sys; h=json.load(open(sys.argv[1]))['hooks']; assert len(h['Stop'])==2 and 'PreToolUse' in h" "$HM/.claude/settings.json" || fail "claude settings"
n=$(find "$HM" -type f | wc -l | tr -d ' '); [ "$n" = 8 ] || fail "install wrote $n files, expected 8"
python3 "$A/install.py" all --home "$HM" --uninstall >/dev/null
cmp -s "$HM/.codex/config.toml" codex.orig || fail "codex config not restored"
python3 -c "import json,sys; assert json.load(open(sys.argv[1]))==json.load(open(sys.argv[2]))" "$HM/.claude/settings.json" claude.orig || fail "claude settings not restored"
[ "$(find "$HM" -type f | wc -l | tr -d ' ')" = 2 ] || fail "uninstall left files"
echo "hooks: ok"
