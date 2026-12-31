#!/bin/sh
# Differential end-to-end check of C18 (mochid + remote): the same agent
# workflow run locally (store and workspaces in one directory) and remotely
# (`--remote URL` against mochid serving a copy of the same checked genesis) must
# print the same output, exit with the same codes, write the same workspace files,
# and leave byte-identical store files and the same event log (timestamps aside).
# Then clone must reproduce the server's store byte for byte, the forge
# must answer over HTTP, and refusals must refuse and write nothing.
# Usage: [MOCHI_TEST_EXPORT=0] tools/remote_test.sh   (needs python3)
#   after `lake build mochi mochid mogi`; MOCHI_TEST_EXPORT=0 skips Git mirror
#   fixtures and needs only mochi/mochid.
. "$(dirname "$0")/fuzz/checked_store.sh"
set -e
command -v python3 >/dev/null 2>&1 || { echo "FAIL: python3 is not on PATH, and this suite needs it (see C27-R-daemon-crash-flake); a suite that cannot run has NOT passed" >&2; exit 1; }
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
T=$(mktemp -d); cd "$T"
PID=; BPID=
trap '[ -n "$PID" ] && kill $PID;
      [ -n "$BPID" ] && kill -9 $BPID 2>/dev/null; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
# C27-R-daemon-crash-flake: a derived port (PORT + N) is not free just because PORT
# was; a helper server bound to one failed with EADDRINUSE about once in nine runs.
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT

mkdir L S C src
printf 'def a():\n    return 1\n\n\ndef b():\n    return 2\n' > src/lib.py
printf 'from lib import a\nprint(a())\n' > src/main.py
printf 'a\nb\n' > src/dq.txt
checked_store "$M" L src || fail "genesis"
cp -R L/.mochi S/.mochi; mkdir BB; cp -R L/.mochi BB/.mochi
start_server() {
  (cd S && exec "$B/mochid" serve --port $PORT) > daemon.log 2>&1 & PID=$!
  for i in $(seq 100); do grep -q ready daemon.log 2>/dev/null && break; sleep 0.1; done
}
start_server

n=0
# both CMD...: run locally in L and remotely in C; same stdout and stderr (private proposal
# keys are random, and only a remote landing notes what main changed since), same exit code
both() {
  n=$((n + 1))
  set +e
  lo=$(cd L && $M "$@" 2>&1); lrc=$?
  ro=$(cd C && $M "$@" --remote $URL 2>&1); rrc=$?
  set -e
  [ "$lrc" = "$rrc" ] || fail "step $n ($*): exit local $lrc, remote $rrc: $lo | $ro"
  [ "$(printf '%s\n' "$lo" | plain)" = "$(printf '%s\n' "$ro" | grep -v '^note: main changed ' | plain)" ] || fail "step $n ($*): output differs:
local:  $lo
remote: $ro"
}
plain() { sed 's/P-[A-Za-z0-9_-]\{24\}/P-KEY/g'; }
stores() { sha256sum L/.mochi/objects L/.mochi/log L/.mochi/events.jsonl S/.mochi/objects S/.mochi/log S/.mochi/events.jsonl; }
expect() { [ "$rrc" = "$1" ] || fail "step $n: exit $rrc, expected $1: $ro"; }
# refuse RC CMD...: `both`, expecting RC, with neither store nor either workspace tree changed
refuse() {
  want=$1; shift; before=$(stores)
  rm -rf L.ws C.ws; cp -R L/ws L.ws; cp -R C/ws C.ws
  both "$@"; expect "$want"
  [ "$before" = "$(stores)" ] || fail "step $n ($*): a refusal wrote to a store"
  diff -r L.ws L/ws >/dev/null && diff -r -x status-basis -x status-tip C.ws C/ws >/dev/null || fail "step $n ($*): a refusal changed a workspace"
}
# private WS FILE: land it on both sides, refused, with the exact bytes kept in a proposal
private() {
  refuse 1 land "$1" --json
  for side in lo ro; do
    eval "key=\$(printf '%s\n' \"\$$side\" | awk '/^private proposal P-/{print \$3}')"
    [ -n "$key" ] || fail "step $n: no private proposal: $lo | $ro"
    $M proposal file "$key" "$2" | cmp - "C/ws/$1/$2" || fail "step $n: the proposal lost $2"
  done
}
# edit WS: the same edit in both workspaces
edit() { ws=$1; shift; (cd L/ws/$ws && sh -c "$*"); (cd C/ws/$ws && sh -c "$*"); }

both workspace new alice --base 1 --json; expect 0
both workspace new bob --base 1; expect 0
refuse 1 workspace new alice --base 1 --json    # exists
refuse 1 workspace new x --base 9               # not landed
refuse 1 workspace new ../x --base 1            # name
edit alice "sed -i.bak 's/return 1/return 10/' lib.py && rm lib.py.bak"
edit bob "printf 'lib.py\nmain.py\n' > .mochi/reads && printf 'from lib import a\nprint(a() + 1)\n' > main.py"
both land alice --json; expect 0
private bob main.py                             # stale: it read lib.py
refuse 1 refresh bob --json                     # and it has not seen the new lib.py
both conflicts --json; expect 0
both workspace new bob2 --base head --from bob; expect 0
edit bob2 "printf 'lib.py\nmain.py\n' > .mochi/reads"
both land bob2 --json; expect 0
both refresh alice; expect 0
both workspace new carol --base head; expect 0
edit alice "sed -i.bak 's/return 2/return 20/' lib.py && rm lib.py.bak"
edit carol "sed -i.bak 's/return 2/return 30/' lib.py && rm lib.py.bak"
both land alice; expect 0
private carol lib.py
refuse 3 refresh carol --json                   # both sides, nothing moved
echo "$ro" | grep -q '"sides":\[{"path":"lib.py"' || fail "refresh does not show the sides: $ro"
both conflicts; expect 0
both workspace new res --base head --json; expect 0
edit res "printf 'def a():\n    return 10\n\n\ndef b():\n    return 50\n' > lib.py && printf 'lib.py\nmain.py\n' > .mochi/reads"
refuse 1 resolve F9 --workspace res             # no such item
refuse 1 resolve F1 L3 L5 --workspace res --json
echo "$ro" | grep -q '"committed":false' || fail "an unknown resolve claims a commit: $ro"
both land --intent "decide b" --json res; expect 0
both conflicts --json; expect 0
both conflicts --all; expect 0
# C31-G6: remote log, history, blame (the forge's GET endpoints as commands)
o=$(cd C && $M log -n 2 --remote $URL) || fail "log: $o"
[ "$(echo "$o" | wc -l | tr -d ' ')" = 2 ] || fail "log -n 2: $o"
o=$(cd C && $M history lib.py --remote $URL) || fail "history: $o"
echo "$o" | grep -q "^ *[0-9][0-9]* res  *decide b" || fail "history lib.py: $o"
o=$(cd C && $M blame lib.py --remote $URL) || fail "blame: $o"
echo "$o" | grep -q "| *return 10" || fail "blame lib.py: $o"
# three edits of one line: each loser keeps its bytes and is decided on main's head
for w in dq1 dq2 dq3; do both workspace new $w --base head; expect 0; done
edit dq1 "printf 'a1\nb\n' > dq.txt"
edit dq2 "printf 'a2\nb\n' > dq.txt && echo dq.txt > .mochi/reads"
edit dq3 "printf 'a3\nb\n' > dq.txt && echo dq.txt > .mochi/reads"
both land dq1; expect 0
private dq2 dq.txt; private dq3 dq.txt
both workspace new dqr --base head; expect 0
both workspace new dqs --base head; expect 0
edit dqr "printf 'a12\nb\n' > dq.txt"
edit dqs "printf 'a13\nb\n' > dq.txt"
both land dqr; expect 0
private dqs dq.txt; refuse 3 refresh dqs --json
both workspace new dqt --base head; expect 0
edit dqt "printf 'a123\nb\n' > dq.txt"
both land dqt --json; expect 0
# the same path added twice: refused by name, and the server's main still reads
both workspace new t1 --base head; expect 0
both workspace new t2 --base head; expect 0
for w in t1 t2; do edit $w "printf 'hello\n' > same.txt"; done
both land t1; expect 0
before=$(stores)                                 # the server refuses before planning, so the words differ
for side in "L" "C --remote $URL"; do
  set -- $side; d=$1; shift
  set +e; o=$(cd $d && $M land t2 "$@" 2>&1); rc=$?; set -e
  [ "$rc" = 1 ] || fail "t2 in $d: exit $rc: $o"
  echo "$o" | grep -q "directory-tree conflicts.*same.txt.*nothing was changed" || fail "the refusal in $d does not name the path: $o"
  key=$(echo "$o" | awk '/^private proposal P-/{print $3}')
  $M proposal file "$key" same.txt | cmp - $d/ws/t2/same.txt || fail "the proposal in $d lost same.txt"
done
[ "$before" = "$(stores)" ] || fail "a refused tree conflict wrote to a store"
for q in files conflicts tree histories raws bundle changes change/1 blame/same.txt raw/same.txt history/same.txt search/hello; do
  c=$(curl -s -o /dev/null -w '%{http_code}' "$URL/api/forge/$q")
  [ "$c" = 200 ] || fail "forge $q answered $c after a refused tree conflict"
done
both refresh res; expect 0                      # the clone tests below land res on the head
set +e; o=$(cd C && $M blame no/such --remote $URL 2>&1); rc=$?; set -e
[ "$rc" = 1 ] && echo "$o" | grep -q "no file no/such" || fail "blame of a missing file: $rc $o"
both obligations --json; expect 0
refuse 1 workspace rm bob --json                # unlanded edits
both workspace rm bob --discard-unlanded --json; expect 0
both land bob; expect 1                         # no workspace

# the stores, workspaces and event logs agree
cmp L/.mochi/objects S/.mochi/objects || fail "objects differ"
cmp L/.mochi/log S/.mochi/log || fail "logs differ"
strip() { sed 's/"ts":[0-9]*,//' "$1"; }
[ "$(strip L/.mochi/events.jsonl)" = "$(strip S/.mochi/events.jsonl)" ] || fail "event logs differ"
# Remote-only metadata: the URL, the optional canonical status dictionary and the manifest.
for f in C/ws/*/.mochi/remote; do [ "$(cat "$f")" = "$URL" ] || fail "remote not recorded in $f"; done
diff -r -x remote -x status-basis -x status-tip -x rows L/ws C/ws || fail "workspaces differ"
echo "remote = local: $n commands, identical stores, events, workspaces and output"

# `clone` reproduces the store, before and after another landing
clone_is_exact() {
  $M clone $URL "$1" >/dev/null || fail "clone $1"
  cmp "$1/.mochi/objects" S/.mochi/objects && cmp "$1/.mochi/log" S/.mochi/log || fail "clone $1 differs"
  [ "$(cat "$1/.mochi/remote")" = "$URL" ] || fail "remote not saved"
}
clone_is_exact K
[ "$(cd K && $M show lib.py | tail -1)" = "    return 50" ] || fail "clone content"
echo '# more' >> C/ws/res/main.py
(cd C && $M land res --remote $URL >/dev/null)
clone_is_exact K2
[ "$(cd K2 && $M show main.py | tail -1)" = "# more" ] || fail "cloned content"
echo "clone: byte-identical to the server"

# the forge over HTTP
# the change list served is the one `mochi forge changes` prints for a clone of the server's store
# now (the stores diverged from L above), and holds the workflow's changes
curl -sf $URL/api/forge/changes > served.json || fail "forge changes"
$M clone $URL FC >/dev/null && (cd FC && $M forge changes) > local.json || fail "forge changes: clone"
python3 -c 'import json; s=json.load(open("served.json")); l=json.load(open("local.json")); assert s == l, "served differs from local"; assert len(s["changes"]) >= 7' \
  || fail "forge changes (served differs from a clone's, or too few)"
curl -sf $URL/api/forge/blame/lib.py | grep -q '"hunks"' || fail "forge blame"
[ "$(curl -s -o /dev/null -w '%{http_code}' $URL/api/forge/nope)" = 404 ] || fail "forge 404"
[ "$(curl -s -o /dev/null -w '%{http_code}' -X POST --data-binary 'junk' $URL/api/v1)" = 200 ] || fail "junk"
set +e; o=$(cd C && printf 'x' | $M conflicts --remote http://127.0.0.1:1 2>&1); rc=$?; set -e
[ $rc = 1 ] || fail "unreachable remote exit $rc"
# A timed-out request can still be running. Require the client to direct
# the agent to verify the outcome and wait before retrying.
retry_hint() {
  case "$1" in
    *"almost certainly not applied"*) fail "unsafe retry advice: $1" ;;
    *"FIRST find out whether it landed"*"mochi log"*"mochi workspace status"*"Only send it again once the first attempt has finished"*"a retry is idempotent"*) ;;
    *) fail "missing verification or retry instructions: $1" ;;
  esac
}
case "$o" in *"did not answer"*"It may have been applied"*) ;; *) fail "unreachable, hint: $o" ;; esac
retry_hint "$o"
# a 502, which is what Caddy answers while mochid restarts: the same situation
NP=$(python3 "$R/tools/remote/free_port.py")
python3 -c '
import socketserver, sys
class H(socketserver.StreamRequestHandler):
    def handle(self):
        self.rfile.read(1)
        self.wfile.write(b"HTTP/1.1 502 Bad Gateway\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
socketserver.TCPServer.allow_reuse_address = True
socketserver.TCPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
' $NP & NPID=$!
sleep 0.5
set +e; o=$(cd C && $M conflicts --remote http://127.0.0.1:$NP 2>&1); rc=$?; set -e
kill -9 $NPID 2>/dev/null
[ $rc = 1 ] || fail "502 exit $rc"
case "$o" in *"did not answer"*) ;; *) fail "502 hint: $o" ;; esac
retry_hint "$o"
# a connection that drops mid-exchange is NOT the same: it may have been applied
DROP_PORT=$(python3 "$R/tools/remote/free_port.py")
python3 -c '
import socketserver, sys
class H(socketserver.StreamRequestHandler):
    def handle(self):
        self.rfile.read(1); self.connection.close()
socketserver.TCPServer.allow_reuse_address = True
socketserver.TCPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
' $DROP_PORT & NPID2=$!
sleep 0.5
set +e; o=$(cd C && $M conflicts --remote http://127.0.0.1:$DROP_PORT 2>&1); rc=$?; set -e
kill -9 $NPID2 2>/dev/null
case "$o" in *"may or may not have been applied"*) ;;
  *) fail "a dropped connection is not told apart from a server that never answered: $o" ;; esac
retry_hint "$o"
echo "forge over HTTP, malformed requests and unreachable remotes: ok (and the hint says which)"
# protocol versions: a client of another version is told to upgrade, in a reply it can decode
V=$(sed -n 's/^def version : UInt8 := \([0-9]*\).*/\1/p' "$R/spec/Mochi/Remote/Wire.lean")
OLD=$((V - 1))
printf "\\$(printf %03o $OLD)\\001\\000" | curl -s -X POST --data-binary @- $URL/api/v1/read > old.reply
[ "$(od -An -N1 -tu1 old.reply | tr -d ' ')" = "$OLD" ] || fail "an old client's refusal is not in its version"
LC_ALL=C grep -aq "upgrade your mochi client" old.reply || fail "an old client is not told to upgrade: $(cat old.reply)"
# a reply from a server of a newer version (a stand-in that answers version V+1 bytes)
VP=$(python3 "$R/tools/remote/free_port.py")
python3 -c '
import http.server, sys
class H(http.server.BaseHTTPRequestHandler):
    def do_POST(self):
        self.rfile.read(int(self.headers["Content-Length"]))
        b = bytes([int(sys.argv[2]), 0, 0]); self.send_response(200)
        self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    def log_message(self, *a): pass
http.server.HTTPServer(("127.0.0.1", int(sys.argv[1])), H).handle_request()
' $VP $((V + 1)) & VPID=$!
sleep 0.5
set +e; o=$(cd C && $M search x --remote http://127.0.0.1:$VP 2>&1); rc=$?; set -e
wait $VPID 2>/dev/null || true
[ $rc = 1 ] || fail "newer-server reply exit $rc: $o"
case "$o" in *"upgrade your mochi client"*) ;; *) fail "a client behind the server is not told to upgrade: $o" ;; esac
echo "protocol versions: old clients and old servers are told which side to upgrade"
# C27-R-resolve-read-400: a body that cannot be read says WHICH, because the two
# failures are not the same answer. Both used to be `400 short or slow body`, and
# the slow half fired on valid landings: the deadline was bodyGraceMs plus the
# size at an assumed 1 MiB/s, so a 20.34 MiB request (what one of Mochi's own
# workspaces weighs, measured) had 50 s to arrive and was refused on a domestic
# uplink. The wait is now per chunk, so a body that keeps arriving is never
# refused for being slow.
BPORT=$(python3 "$R/tools/remote/free_port.py")
echo tok > bb-token
(cd BB && exec "$B/mochid" serve --port $BPORT --token-file ../bb-token --body-idle-ms 400) > bb.log 2>&1 & BPID=$!
for i in $(seq 100); do curl -s -o /dev/null http://127.0.0.1:$BPORT/api 2>/dev/null && break; sleep 0.1; done
BH='POST /api/v1 HTTP/1.1\r\nHost: x\r\nAuthorization: Bearer tok\r\nContent-Length: 1000\r\n\r\n'
# a body that ends early: sending it again will not help, and the reply says so
o=$(printf "${BH}short" | python3 -c '
import socket, sys
with socket.create_connection(("127.0.0.1", int(sys.argv[1])), timeout=10) as sock:
    sock.sendall(sys.stdin.buffer.read())
    sock.shutdown(socket.SHUT_WR)
    sys.stdout.buffer.write(sock.makefile("rb").read())
' "$BPORT" | tr -d '\r')
case "$o" in "HTTP/1.1 400 Bad Request"*) ;; *) fail "short body: $(printf '%s' "$o" | head -1)" ;; esac
case "$o" in *"the head declared 1000 bytes and the connection ended after 5"*) ;;
  *) fail "the short body does not say what arrived: $o" ;; esac
case "$o" in *"will not help"*) ;; *) fail "the short body does not say retrying will not help: $o" ;; esac
# a body that stops arriving: a timeout, a different status, and worth retrying
o=$( (printf "$BH"; sleep 2) | nc -w 10 127.0.0.1 $BPORT | tr -d '\r')
case "$o" in "HTTP/1.1 408 Request Timeout"*) ;; *) fail "stalled body: $(printf '%s' "$o" | head -1)" ;; esac
case "$o" in *"stopped arriving"*) ;; *) fail "the stalled body does not say so: $o" ;; esac
case "$o" in *"can be sent again"*) ;; *) fail "the stalled body does not say it can be retried: $o" ;; esac
# and a body that keeps arriving is not refused, however slowly it comes
o=$( (printf "$BH"; for i in 1 2 3 4 5; do printf '%0.sx' $(seq 200); sleep 0.2; done) |
  nc -w 10 127.0.0.1 $BPORT | tr -d '\r')
case "$o" in "HTTP/1.1 200 OK"*) ;;
  *) fail "a body arriving in 200 ms steps was refused: $(printf '%s' "$o" | head -1)" ;; esac
# and both are in the journal, with the status and reason that tell them apart
grep -q "status=400 reason=short-body outcome=refused" bb.log ||
  fail "no journal line for the short body: $(grep -c 'outcome=refused' bb.log) refusal lines"
grep -q "status=408 reason=body-stalled outcome=refused" bb.log ||
  fail "no journal line for the stalled body: $(grep -c 'outcome=refused' bb.log) refusal lines"
kill -9 $BPID 2>/dev/null; BPID=
echo "request bodies: a short one and a stalled one answer differently and are journalled, and a slow one is not refused"

# client upgrades (mochi upgrade, MOCHI_AUTO_UPGRADE)
sh "$R/tools/remote/upgrade_test.sh" > upgrade.log 2>&1 || fail "client upgrades: $(cat upgrade.log)"
sed 's/^PASS$/client upgrades: ok/' upgrade.log
if [ "${MOCHI_TEST_EXPORT:-1}" = 1 ]; then
  sh "$R/tools/remote/keepmodes_test.sh" > keepmodes.log 2>&1 || fail "mirror modes: $(cat keepmodes.log)"
  sed 's/^PASS$/mirror keeps modes: ok/' keepmodes.log
  sh "$R/tools/remote/mirror_guard_test.sh" > mguard.log 2>&1 || fail "mirror guard: $(cat mguard.log)"
  sed 's/^PASS$/mirror refuses a destructive export: ok/' mguard.log
else
  echo "Mochi-only remote suite: Git mirror fixtures skipped (MOCHI_TEST_EXPORT=0)"
fi
python3 "$R/tools/remote/mirror_empty_test.py" "$M"
python3 "$R/tools/remote/cli_get_modes_test.py" "$M" "$B/mochid"
echo PASS
