#!/bin/sh
# Replaying a received submission must never append twice or reapply effects.
set -e
command -v python3 >/dev/null 2>&1 || { echo "FAIL: python3 is not on PATH, and this suite needs it (see C27-R-daemon-crash-flake); a suite that cannot run has NOT passed" >&2; exit 1; }
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
. "$R/tools/fuzz/checked_store.sh"
T=$(mktemp -d); cd "$T"
PID=; trap '[ -n "$PID" ] && kill $PID; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
n=0
# retry DIR WS LANDCMD...: land, put the workspace's marker back, land again
retry() {
  d=$1; ws=$2; shift 2; n=$((n + 1))
  cp $d/ws/$ws/.mochi/base base.saved; cp $d/ws/$ws/.mochi/reads reads.saved 2>/dev/null || : > reads.saved
  set +e; o1=$(cd $d && $M "$@"); c1=$?; set -e
  [ "$c1" = 0 ] || fail "initial request $n: $o1"
  b1=$(cat $d/ws/$ws/.mochi/base)
  cp base.saved $d/ws/$ws/.mochi/base; cp reads.saved $d/ws/$ws/.mochi/reads
  "$hook"
  cp $SD/.mochi/objects o.before; cp $SD/.mochi/log l.before
  set +e; o2=$(cd $d && $M "$@"); c2=$?; set -e
  cmp -s o.before $SD/.mochi/objects && cmp -s l.before $SD/.mochi/log || fail "retry $n ($*) landed again"
  [ "$c1" = "$c2" ] || fail "retry $n ($*): exit $c1 then $c2"
  [ "$o1" = "$o2" ] || fail "retry $n ($*): reply differs:
first: $o1
retry: $o2"
  [ "$(cat $d/ws/$ws/.mochi/base)" = "$b1" ] || fail "retry $n: base not moved to the original change"
}
nohook() { :; }

mkdir L src
printf 'def a():\n    return 1\n\n\ndef b():\n    return 2\n' > src/lib.py
printf 'from lib import a\nprint(a())\n' > src/main.py
checked_store "$M" L src
SD=L; hook=nohook
(cd L && $M workspace new alice --base 1 >/dev/null && $M workspace new bob --base 1 >/dev/null &&
  $M workspace new carol --base 1 >/dev/null)
sed -i.bak 's/return 1/return 10/' L/ws/alice/lib.py; rm L/ws/alice/lib.py.bak
retry L alice land --intent "a ten" alice --json                 # retried at once
echo bob >L/ws/bob/doc
(cd L && stale_proposal "$M" . bob doc --json)
(cd L && "$M" refresh bob && "$M" land bob)
(cd L && "$M" refresh carol)
echo carol >L/ws/carol/note
landothers() {
  (cd L && "$M" workspace new mover --base head && echo move >ws/mover/more && "$M" land mover)
}
hook=landothers
retry L carol land --intent "content" carol --json
(cd L && "$M" show note) | cmp - L/ws/carol/note
hook=nohook
# remotely, through mochid
mkdir S C; cp -R L/.mochi S/.mochi; SD=S
# C27-R-daemon-crash-flake: ports came from `$$ % 20000`, so a run whose PID lined up
# with anything else holding that number took a port that was already in use. The
# daemon then failed to bind and the client reached the OTHER listener, which is how
# `workspace new q` succeeded against a foreign store and the suite died two lines
# later on a missing D.lean. Ask the kernel for free ports instead, and check below
# that the daemon answering is serving OUR store.
PORT=$(python3 "$R/tools/remote/free_port.py" 2 | head -1)
PORT2=$(python3 "$R/tools/remote/free_port.py" 2 | tail -1)
[ -n "$PORT" ] && [ -n "$PORT2" ] || fail "could not get free ports"
URL=http://127.0.0.1:$PORT
(cd "$T/S" && exec "$B/mochid" serve --port $PORT) > daemon.log 2>&1 & PID=$!
ready=no
for i in $(seq 100); do grep -q ready daemon.log 2>/dev/null && { ready=yes; break; }; sleep 0.1; done
[ "$ready" = yes ] || fail "the daemon did not report ready on $URL within 10s (startup budget, not an assertion); log: $(tail -3 daemon.log | tr '\n' '|')"
# whose store is answering? main.py is in L (and so in S) and nowhere else here, so a
# foreign daemon on this port is named here rather than three assertions later.
# Whose store is on this port? Compare the served history with the store on disk: the
# daemon serves $T/$SD, whose log this suite can read lock-free. A file probe is no good
# here because the suite deliberately conflicts its files, and `show` of a conflicted
# path errors for an honest reason. A foreign daemon is named now, not three assertions
# later, which is what C27-R-daemon-crash-flake cost.
served_matches() {
  sm_want=$(cd "$T/$1" && $M log -n 100000 | wc -l | tr -d ' ')
  sm_got=$($M log -n 100000 --remote $URL 2>/dev/null | wc -l | tr -d ' ')
  [ -n "$sm_want" ] && [ "$sm_want" = "$sm_got" ]
}
served_matches S || fail "the daemon on $URL is not serving this suite's store (it has $($M log -n 100000 --remote $URL 2>/dev/null | wc -l | tr -d ' ') changes, the store on disk has $(cd "$T/S" && $M log -n 100000 | wc -l | tr -d ' ')); another process holds that port"
(cd C && $M workspace new dave --base head --remote $URL >/dev/null)
echo '# dave' >> C/ws/dave/main.py
retry C dave land dave --json --remote $URL
echo "remote retry: ok"
kill "$PID"; wait "$PID" 2>/dev/null || :; PID=
# Serve an independent, authenticated, known store on the second port.
mkdir P4R
cp -R L/.mochi P4R/
SD=P4R; PORT=$PORT2; URL=http://127.0.0.1:$PORT
(cd P4R && exec "$B/mochid" serve --port "$PORT") >daemon2.log 2>&1 & PID=$!
for i in $(seq 100); do grep -q 'ready on' daemon2.log && break; sleep .1; done
grep -q 'ready on' daemon2.log || fail "the daemon did not report ready on $URL"
served_matches P4R || fail "another process holds that port"
mkdir C2
(cd C2 && "$M" workspace new q --base head --remote "$URL")
echo 'theorem unit : 2 = 2 := rfl' >C2/ws/q/D.lean
retry C2 q land --intent "q proof" q --json --remote "$URL"
(cd P4R && "$M" show D.lean) | cmp - C2/ws/q/D.lean
echo PASS
