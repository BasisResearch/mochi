#!/bin/sh
# A refresh refused because the server did not answer must SAY SO, not blame modes
# (C27-R-refresh-mode-check-diagnosis).
#
# `mochi refresh` classifies the workspace's byte edits before it writes anything, so that
# an edited file keeps its mode (C3 over modes). It gets that classification by running
# `mochi workspace status WS --json` against the remote. Every way that subprocess could
# fail used to print one line -- "cannot verify workspace byte edits for mode preservation;
# run workspace status and retry" -- including the daemon being down or restarting, which
# is what a redeploy looks like from the client. On a workspace whose edits are all plain
# text that reads as a mode-preservation defect, and it sent a real investigation (this
# item) a day in the wrong direction.
#
# Checked here, against a scratch daemon:
#   1. a workspace behind head with PLAIN edits refreshes: the edit is kept, the base moves
#   2. with the daemon stopped, the refusal names the SERVER, not modes, and repeats the
#      status command's own diagnosis
#   3. that refusal still writes nothing: base marker and the edit are untouched
#   4. the mode-relevant refusal still exists and still points at `workspace status`:
#      a base marker that disagrees with the status is refused, saying so
# Usage: tools/fuzz/regress/refresh_mode_check_names_the_server.sh   (after `lake build mochi mochid`)
set -e
R=$(cd "$(dirname "$0")/../../.." && pwd); B=$R/spec/.lake/build/bin
T=$(mktemp -d); Q=
cleanup() { [ -n "$Q" ] && kill "$Q" 2>/dev/null; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "FAIL: $1"; exit 1; }

mkdir -p "$T/src"; printf 'one\n' > "$T/src/a.txt"
mkdir "$T/S"; cd "$T/S"
"$B/mochi" init >/dev/null
"$B/mochi" snapshot --agent setup "$T/src" >/dev/null
echo tok > "$T/token"; MOCHI_TOKEN=tok; export MOCHI_TOKEN
# A scratch store in a temp dir, as wsrm_discards_unlanded.sh does: the floor guards real
# stores on a full disk, not a fixture that makes two changes. Without this the fixture
# fails at `workspace new` whenever the machine is under the floor, which says nothing
# about what it is checking.
export MOCHI_DISK_FLOOR=0
PORT=$((31000 + $$ % 9000)); URL=http://127.0.0.1:$PORT
("$B/mochid" serve --port $PORT --token-file "$T/token" --hot) > "$T/s.log" 2>&1 &
Q=$!
i=0; while [ $i -lt 600 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null && break; i=$((i+1)); sleep 0.2; done
[ $i -lt 600 ] || fail "the scratch daemon never became ready"

base=$("$B/mochi" log -n 1 --remote "$URL" | awk 'NR==1{print $1}')
"$B/mochi" workspace new w1 --base "$base" --remote "$URL" >/dev/null || fail "workspace new w1"
"$B/mochi" workspace new m1 --base head --remote "$URL" >/dev/null || fail "workspace new m1"
printf 'ahead\n' > ws/m1/ahead.txt
"$B/mochi" land --agent other --intent ahead m1 --remote "$URL" >/dev/null || fail "land m1"
printf 'edited by the agent\n' > ws/w1/a.txt      # a PLAIN text edit, nothing about modes

# 1. the ordinary case still works
"$B/mochi" refresh w1 --remote "$URL" > "$T/ok.log" 2>&1 || fail "refresh of plain edits was refused: $(head -2 "$T/ok.log")"
[ "$(cat ws/w1/.mochi/base)" != "$base" ] || fail "refresh did not move the base"
[ "$(head -1 ws/w1/a.txt)" = "edited by the agent" ] || fail "refresh did not keep the plain edit"

# 2. the server goes away, as in a redeploy
printf 'edited again\n' > ws/w1/a.txt
at=$(cat ws/w1/.mochi/base)
kill "$Q" 2>/dev/null; Q=
i=0; while [ $i -lt 100 ]; do curl -s -o /dev/null "$URL/api" 2>/dev/null || break; i=$((i+1)); sleep 0.1; done
if "$B/mochi" refresh w1 --remote "$URL" > "$T/down.log" 2>&1; then
  fail "refresh succeeded with no server"
fi
msg=$(tr -d '\n' < "$T/down.log")
# The regression guarded here is the OLD refusal sentence, which named modes as the
# problem and said nothing about the server. The new message may still explain what the
# classification was FOR, as long as it leads with the real cause and carries the
# diagnosis, which the two checks below require.
case "$msg" in
  *"cannot verify workspace byte edits for mode preservation"*)
    fail "the old mode-preservation refusal is back: $msg" ;;
esac
case "$msg" in
  *"could not read this workspace's status"*) ;;
  *) fail "the refusal does not say the status could not be read: $msg" ;;
esac
case "$msg" in
  *"could not be reached"* | *"down or restarting"* | *"Could not connect"*) ;;
  *) fail "the refusal does not repeat the status command's own diagnosis: $msg" ;;
esac

# 3. and it wrote nothing
[ "$(cat ws/w1/.mochi/base)" = "$at" ] || fail "the refused refresh moved the base marker"
[ "$(head -1 ws/w1/a.txt)" = "edited again" ] || fail "the refused refresh touched the edit"

# 4. the mode-relevant refusal is still there, and still names `workspace status`
printf '%s\n' 999999 > ws/w1/.mochi/base
if "$B/mochi" refresh w1 --remote "$URL" > "$T/mism.log" 2>&1; then
  fail "refresh accepted a base marker that no status can confirm"
fi
case "$(tr -d '\n' < "$T/mism.log")" in
  *"workspace status"*) ;;
  *) fail "the mismatch refusal no longer points at workspace status: $(tr -d '\n' < "$T/mism.log")" ;;
esac

echo PASS
