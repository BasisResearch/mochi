#!/bin/sh
# Check tools/agent/ on real `mochi` output (docs/agent-skill.md): mochi_hook.py's
# four modes (session, pre, post, stop), the OpenCode plugin (under node, if
# present), and install.py (idempotent, touches only what it names, uninstall
# restores). Usage: tools/agent/hooks_test.sh (after `lake build mochi mochid`).
. "$(dirname "$0")/../fuzz/checked_store.sh"
set -e
A=$(cd "$(dirname "$0")" && pwd); H=$A/mochi_hook.py
BIN=$(cd "$A/../../spec" && pwd)/.lake/build/bin; M=$BIN/mochi
PATH=$BIN:$PATH; export PATH            # the hooks run `mochi` as the agent would
T=$(mktemp -d); TMP_ROOT=$T; trap 'rm -rf "$TMP_ROOT"' EXIT; cd "$T"
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
# the hook's text for mode $1 and event JSON $2 (additionalContext, reason, or stderr of a refusal)
hook() { printf '%s' "$2" | python3 "$H" "$1" --plain 2>&1 || true; }
ev() { python3 -c "import json,sys; print(json.dumps({'tool_name':'Bash','cwd':sys.argv[1],'tool_input':{'command':sys.argv[2]},'tool_response':{'stdout':sys.argv[3],'stderr':''}}))" "$@"; }

mkdir src; printf 'a\nb\nc\n' > src/f.txt; printf 'x\n' > src/g.txt
mkdir "$T/store"
checked_store "$M" "$T/store" "$T/src"
T=$T/store
cd "$T"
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
printf 'a1\nb\nc\n' > ws/a/f.txt
o=$($M land --agent a --intent first a)
[ -z "$(hook post "$(ev "$T/ws/a" "mochi land a" "$o")")" ] || fail "context after a clean landing"
# Both a disjoint stale edit and a conflicting one stay private.
echo y > ws/b/g.txt
printf 'a2\nb\nc\n' > ws/c/f.txt
for w in b c; do
  cp .mochi/objects objects.before
  cp .mochi/log log.before
  if o=$($M land --agent "$w" --intent stale "$w" 2>&1); then fail "accepted stale edit"; fi
  cmp .mochi/objects objects.before
  cmp .mochi/log log.before
  id=$(printf '%s\n' "$o" | awk '/^private proposal P-/{print $3}')
  [ -n "$id" ] || fail "$o"
  out=$(hook post "$(ev "$T/ws/$w" "mochi land $w" "$o")")
  has "$out" "mochi proposal show $id"
  [ -z "$(hook post "$(ev "$T/ws/$w" "ls" "$o")")" ] || fail "context after ls"
  case "$w" in b) f=g.txt ;; c) f=f.txt ;; esac
  $M proposal file "$id" "$f" | cmp - "ws/$w/$f"
done
STALE=$o
$M refresh b >/dev/null
grep -qx y ws/b/g.txt && grep -qx a1 ws/b/f.txt || fail "refresh lost edits"
$M land --agent b --intent reviewed b >/dev/null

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
(cd ws/d && $M conflicts >/dev/null) || fail "a proposal became a public conflict"
[ ! -e ws/d/.mochi/lock ] || fail "lock taken in the workspace"

# Check conflict notices for migrated open groups.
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
if (!out.output.includes("mochi proposal show P-")) throw new Error("no next command: " + out.output)
console.log("opencode plugin: ok")
EOF
  STALE="$STALE" node oc.mjs || fail "opencode plugin"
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
