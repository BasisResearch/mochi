#!/bin/sh
# Differential end-to-end check of C18 (mochid + remote): the same agent
# workflow run locally (store and workspaces in one directory) and remotely
# (`--remote URL` against mochid serving a twin store) must print the same
# output, exit with the same codes, write the same workspace files, and leave
# byte-identical store files and the same event log (timestamps aside). Then
# clone --full and pull must reproduce the server's store byte for byte, the forge
# must answer over HTTP, and refusals must refuse.
# Usage: [DAEMON=1] [MOCHI_TEST_EXPORT=0] tools/remote_test.sh   (needs python3)
#   after `lake build mochi mochid mogi`; MOCHI_TEST_EXPORT=0 skips Git mirror
#   fixtures and needs only mochi/mochid.
# Without URL it serves mochid locally with tools/remote/inetd.py.
set -e
command -v python3 >/dev/null 2>&1 || { echo "FAIL: python3 is not on PATH, and this suite needs it (see C27-R-daemon-crash-flake); a suite that cannot run has NOT passed" >&2; exit 1; }
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
T=$(mktemp -d); cd "$T"
PID=; TCPID=; BPID=
trap '[ -n "$PID" ] && kill $PID; [ -n "$TCPID" ] && kill -9 $TCPID 2>/dev/null;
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
(cd L && $M init >/dev/null && $M snapshot --agent setup ../src >/dev/null)
cp -R L/.mochi S/.mochi
start_server() {
  if [ -n "$DAEMON" ]; then
    (cd S && exec "$B/mochid" serve --port $PORT) > inetd.log 2>&1 & PID=$!
  else
    python3 "$R/tools/remote/inetd.py" "$B/mochid" "$T/S" $PORT > inetd.log 2>&1 & PID=$!
  fi
  for i in $(seq 100); do grep -q ready inetd.log 2>/dev/null && break; sleep 0.1; done
}
start_server

n=0
# both CMD...: run locally in L and remotely in C; same stdout, same exit code
both() {
  n=$((n + 1))
  set +e
  lo=$(cd L && $M "$@" 2>&1); lrc=$?
  ro=$(cd C && $M "$@" --remote $URL 2>&1); rrc=$?
  set -e
  [ "$lrc" = "$rrc" ] || fail "step $n ($*): exit local $lrc, remote $rrc: $lo | $ro"
  [ "$lo" = "$ro" ] || fail "step $n ($*): output differs:
local:  $lo
remote: $ro"
}
# both5 CMD...: `both` for a resolve that leaves items open (exit 5), where the remote client
# also prints its hint (stderr) after the reply
both5() {
  lbefore=$(cd L && sha256sum .mochi/objects .mochi/log .mochi/events.jsonl)
  rbefore=$(cd S && sha256sum .mochi/objects .mochi/log .mochi/events.jsonl)
  n=$((n + 1))
  set +e
  lo=$(cd L && $M "$@" 2>&1); lrc=$?
  ro=$(cd C && $M "$@" --remote $URL 2>&1); rrc=$?
  ro=$(printf '%s\n' "$ro" | grep -v "^hint: the requested resolution is incomplete")
  set -e
  [ "$lrc" = 5 ] && [ "$rrc" = 5 ] || fail "step $n ($*): exit local $lrc, remote $rrc, expected 5: $lo"
  [ "$lo" = "$ro" ] || fail "step $n ($*): output differs:
local:  $lo
remote: $ro"
  [ "$lbefore" = "$(cd L && sha256sum .mochi/objects .mochi/log .mochi/events.jsonl)" ] || fail "failed local resolve wrote"
  [ "$rbefore" = "$(cd S && sha256sum .mochi/objects .mochi/log .mochi/events.jsonl)" ] || fail "failed remote resolve wrote"
}

# Construct a historical dropped state with the unchanged core commands.
# The client-facing resolve that used to make it is now an atomic refusal.
core_fixture_both() {
  fixture_ws=$1; fixture_intent=$2
  fixture_base=$(cat "L/ws/$fixture_ws/.mochi/base")
  kill "$PID"; wait "$PID" 2>/dev/null || true; PID=
  left=$(cd L && $M snapshot --on "$fixture_base" --agent "$fixture_ws" --intent "$fixture_intent" --read dq.txt "ws/$fixture_ws")
  right=$(cd S && $M snapshot --on "$fixture_base" --agent "$fixture_ws" --intent "$fixture_intent" --read dq.txt "../C/ws/$fixture_ws")
  [ "$left" = "$right" ] || fail "fixture snapshots differ"
  fixture_id=$(printf '%s\n' "$left" | sed -n 's/^change \([0-9][0-9]*\) submitted$/\1/p')
  (cd L && $M merge "$fixture_id" >/dev/null)
  (cd S && $M merge "$fixture_id" >/dev/null)
  start_server
}
# edit WS: the same edit in both workspaces
edit() { ws=$1; shift; (cd L/ws/$ws && sh -c "$*"); (cd C/ws/$ws && sh -c "$*"); }

both workspace new alice --base 1 --json
both workspace new bob --base 1
both workspace new alice --base 1 --json        # refused: exists
both workspace new x --base 9                   # refused: not landed
both workspace new ../x --base 1                # refused: name
edit alice "sed -i.bak 's/return 1/return 10/' lib.py && rm lib.py.bak"
edit bob "printf 'lib.py\nmain.py\n' > .mochi/reads && printf 'from lib import a\nprint(a() + 1)\n' > main.py"
both land alice --json
both land bob --json                            # stale
both conflicts --json
edit alice "sed -i.bak 's/return 2/return 20/' lib.py && rm lib.py.bak"
edit bob "sed -i.bak 's/return 2/return 30/' lib.py && rm lib.py.bak && echo lib.py > .mochi/reads"
both land alice
both land bob                                   # conflicted
both conflicts
both workspace new res --base head --json
edit res "printf 'def a():\n    return 10\n\n\ndef b():\n    return 50\n' > lib.py && printf 'lib.py\nmain.py\n' > .mochi/reads"
both resolve F9 --workspace res                 # refused: unknown item
both resolve F1 L3 L5 --workspace res --json
both conflicts --json
# C31-G10: remote text hides resolved flags (with a count); --all prints what the store prints
set +e; ro=$(cd C && $M conflicts --remote $URL 2>&1); rrc=$?; set -e
echo "$ro" | grep -q "resolved flag(s) hidden; \`mochi conflicts --all\` shows them" || fail "conflicts hides resolved: $ro"
echo "$ro" | grep -q "flagged" && fail "conflicts shows a resolved flag: $ro"
lo=$(cd L && $M conflicts 2>&1) || true
ra=$(cd C && $M conflicts --all --remote $URL 2>&1) || true
[ "$lo" = "$ra" ] || fail "conflicts --all differs from the store's: $lo | $ra"
# C31-G6: remote log, history, blame (the forge's GET endpoints as commands)
o=$(cd C && $M log -n 2 --remote $URL) || fail "log: $o"
[ "$(echo "$o" | wc -l | tr -d ' ')" = 2 ] || fail "log -n 2: $o"
o=$(cd C && $M history lib.py --remote $URL) || fail "history: $o"
echo "$o" | grep -q "^ *[0-9][0-9]* res  *resolve F1 L3 L5" || fail "history lib.py: $o"
o=$(cd C && $M blame lib.py --remote $URL) || fail "blame: $o"
echo "$o" | grep -q "| *return 10" || fail "blame lib.py: $o"
# C27-R-resolve-noread: a resolve with no edits and no --read closes the stale flag it names
both workspace new nr0 --base head
edit nr0 "printf 'one\n' > doc.txt"
both land nr0
both workspace new nr1 --base head
both workspace new nr2 --base head
edit nr1 "printf 'two\n' > doc.txt"
edit nr2 "printf 'doc.txt\n' > .mochi/reads && printf 'x\n' > extra.txt"
both land nr1
both land nr2                                   # stale: it read doc.txt, which nr1 wrote unseen
L=$(cd C && $M conflicts --json --remote $URL | python3 -c "import sys,json; d=json.load(sys.stdin); print(next(i['id'] for i in (d if isinstance(d,list) else d['items']) if i.get('workspace')=='nr2' and i.get('open')))")
both workspace new nrr --base head
both resolve $L --workspace nrr --json          # no edits, no reads: resolved (exit 0)
both conflicts --json
o=$(cd C && $M conflicts --json --remote $URL)
echo "$o" | python3 -c "import sys,json; d=json.load(sys.stdin); it=[i for i in (d if isinstance(d,list) else d['items']) if i['id']=='$L']; sys.exit(0 if it and not it[0]['open'] and it[0]['resolved_by'] else 1)" || fail "resolve $L with no edits left it open: $o"
# C27-R-open-why: a landing whose edits a re-creation dropped stays open after a resolve
# that names only it, and the reply says which F id keeps it open; naming that id closes it
both workspace new dq0 --base head
edit dq0 "printf 'a\nb\n' > dq.txt"
both land dq0
for w in dq1 dq2 dq3; do both workspace new $w --base head; done
edit dq1 "printf 'a1\nb\n' > dq.txt"
edit dq2 "printf 'a2\nb\n' > dq.txt && echo dq.txt > .mochi/reads"
both land dq1
both land dq2                                   # stale and conflicted
both workspace new dqr --base head
edit dq3 "printf 'a3\nb\n' > dq.txt && echo dq.txt > .mochi/reads"
both land dq3                                   # stale and conflicted
ids() { cd C && $M conflicts --json --remote $URL | python3 -c "import sys,json; d=json.load(sys.stdin); its=d if isinstance(d,list) else d['items']; print(next(i['id'] for i in its if i.get('kind')=='file' and i.get('path')=='dq.txt'), *[i['id'] for i in its if i.get('workspace') in ('dq2','dq3') and i.get('open')])"; }
set -- $(ids); FQ=$1; L2=$2; L3=$3
edit dqr "printf 'a12\nb\n' > dq.txt && echo dq.txt > .mochi/reads"
both5 resolve $FQ $L2 --workspace dqr            # atomic refusal, no append
core_fixture_both dqr "resolve $FQ $L2"         # retain legacy dropped-state coverage
both conflicts --json
echo "$ro" | grep -q '"kind":"dropped"' || fail "no historical dropped item"
both workspace new dqs --base head
edit dqs "printf 'a123\nb\n' > dq.txt && echo dq.txt > .mochi/reads"
both5 resolve $L3 --workspace dqs                # open on the dropped edits, and it says so
echo "$ro" | grep -q "no change landed" || fail "resolve $L3 did not report its refusal: $ro"
both conflicts --json
both resolve $FQ $L3 --workspace dqs --json      # names the F id too: closed
[ "$rrc" = 0 ] || fail "resolve $FQ $L3: exit $rrc: $ro"
both refresh res                                # the clone tests below land res on the head
set +e; o=$(cd C && $M blame no/such --remote $URL 2>&1); rc=$?; set -e
[ "$rc" = 1 ] && echo "$o" | grep -q "no file no/such" || fail "blame of a missing file: $rc $o"
both obligations --json
both workspace rm bob --json
both land bob                                   # refused: no workspace

# the stores, workspaces and event logs agree
cmp L/.mochi/objects S/.mochi/objects || fail "objects differ"
cmp L/.mochi/log S/.mochi/log || fail "logs differ"
strip() { sed 's/"ts":[0-9]*,//' "$1"; }
[ "$(strip L/.mochi/events.jsonl)" = "$(strip S/.mochi/events.jsonl)" ] || fail "event logs differ"
# Remote-only metadata: the URL and optional canonical status dictionary.
for f in C/ws/*/.mochi/remote; do [ "$(cat "$f")" = "$URL" ] || fail "remote not recorded in $f"; done
diff -r -x remote -x status-basis -x status-tip L/ws C/ws || fail "workspaces differ"
echo "remote = local: $n commands, identical stores, events, workspaces and output"

# `clone --full` (today's clone, and what `clone` still does) and pull reproduce the store
$M clone --full $URL K >/dev/null || fail "clone"
cmp K/.mochi/objects S/.mochi/objects && cmp K/.mochi/log S/.mochi/log || fail "clone differs"
[ "$(cat K/.mochi/remote)" = "$URL" ] || fail "remote not saved"
[ "$(cd K && $M show lib.py | tail -1)" = "    return 50" ] || fail "clone content"
o=$(cd K && $M pull) || fail "pull"; [ "$o" = "already up to date" ] || fail "pull: $o"
echo '# more' >> C/ws/res/main.py
(cd C && $M land res --remote $URL >/dev/null)
o=$(cd K && $M pull) || fail "pull 2"; case "$o" in pulled*) ;; *) fail "pull 2: $o" ;; esac
cmp K/.mochi/objects S/.mochi/objects && cmp K/.mochi/log S/.mochi/log || fail "pull differs"
[ "$(cd K && $M show main.py | tail -1)" = "# more" ] || fail "pulled content"
# a clone with local changes is refused, and nothing changes
(cd K && $M merge-heads >/dev/null)
cp K/.mochi/log K.log
set +e; o=$(cd K && $M pull 2>&1); rc=$?; set -e
[ $rc = 1 ] || fail "diverged pull exit $rc: $o"
cmp K/.mochi/log K.log || fail "diverged pull changed the store"
echo "clone/pull: byte-identical to the server; diverged pull refused"

# the forge over HTTP
# the change list served is the one `mochi forge changes` prints for a clone of the server's store
# now (the stores diverged from L above), and holds the workflow's changes other than merges
curl -sf $URL/api/forge/changes > served.json || fail "forge changes"
$M clone --full $URL FC >/dev/null && (cd FC && $M forge changes) > local.json || fail "forge changes: clone"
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
# C27-R-forge-files-null: a main with no flattening has no answer to give over
# HTTP either. mochid refuses to *create* one -- the pre-WAL flattenability
# guard (C27-R-tree-dup) answers "this change would introduce directory-tree
# conflicts ... nothing was changed" -- so this serves a store already in that
# state, which is what production was for hours on 2026-12-13, and checks the
# forge replies with an error status instead of null, [] or "noFile" and a 200.
mkdir -p TC/src
printf 'base\n' > TC/src/a.txt
(cd TC && $M init >/dev/null && $M snapshot --agent setup src >/dev/null)
(cd TC && $M workspace new A --base 1 >/dev/null && $M workspace new B --base 1 >/dev/null)
printf 'hello\n' > TC/ws/A/x.txt
(cd TC && $M land A >/dev/null)
printf 'hello\n' > TC/ws/B/x.txt      # independently add the same path from an old base
set +e; (cd TC && $M land B >/dev/null 2>&1); set -e
(cd TC && $M conflicts) | grep -q "tree conflict" || fail "no tree conflict to serve"
TCPORT=$(python3 "$R/tools/remote/free_port.py"); TCURL=http://127.0.0.1:$TCPORT
(cd TC && exec "$B/mochid" serve --port $TCPORT) > tc.log 2>&1 & TCPID=$!
for i in $(seq 100); do curl -s -o /dev/null $TCURL/api 2>/dev/null && break; sleep 0.1; done
for q in files conflicts tree histories raws bundle blame/a.txt raw/a.txt history/a.txt search/base; do
  c=$(curl -s -o /dev/null -w '%{http_code}' "$TCURL/api/forge/$q")
  [ "$c" = 500 ] || fail "forge $q on a main with no flattening answered $c, expected 500"
done
curl -s "$TCURL/api/forge/files" | grep -q "no flattening" || fail "the 500 does not say why"
# the two queries that do not read the tree still answer
for q in changes change/1; do
  c=$(curl -s -o /dev/null -w '%{http_code}' "$TCURL/api/forge/$q")
  [ "$c" = 200 ] || fail "forge $q answered $c, expected 200"
done
curl -sf "$TCURL/api/forge/changes" | grep -q '"changes"' || fail "forge changes over HTTP"
kill -9 $TCPID 2>/dev/null; TCPID=
echo "forge over HTTP: a main with no flattening is an error status that says why, not a 200 with null"

# C27-R-resolve-read-400: a body that cannot be read says WHICH, because the two
# failures are not the same answer. Both used to be `400 short or slow body`, and
# the slow half fired on valid landings: the deadline was bodyGraceMs plus the
# size at an assumed 1 MiB/s, so a 20.34 MiB request (what one of Mochi's own
# workspaces weighs, measured) had 50 s to arrive and was refused on a domestic
# uplink. The wait is now per chunk, so a body that keeps arriving is never
# refused for being slow.
mkdir -p BB/src
printf 'a\n' > BB/src/a.txt
(cd BB && $M init >/dev/null && $M snapshot --agent setup src >/dev/null)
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

# client upgrades (mochi upgrade, MOCHI_AUTO_UPGRADE): once, not per daemon mode
if [ -z "$DAEMON" ]; then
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
fi
python3 "$R/tools/remote/mirror_empty_test.py" "$M"
python3 "$R/tools/remote/cli_get_modes_test.py" "$M" "$B/mochid"
echo PASS
