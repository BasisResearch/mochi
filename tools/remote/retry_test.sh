#!/bin/sh
# Retried landings (C18): a landing whose reply was lost is retried with the
# same workspace (its base marker and captured reads as they were, since the
# client never saw the reply). The retry must not land again (store files
# byte-identical), must print exactly the original reply and exit code, and
# must move the base to the original change. Checked right after the
# landing, after other agents landed meanwhile, for `resolve`, for a head
# workspace after main moved, for a landing P4 rewrote (D17), and remotely
# through mochid.
# Usage: tools/remote/retry_test.sh   (after `lake build mochi mochid`; needs python3)
set -e
command -v python3 >/dev/null 2>&1 || { echo "FAIL: python3 is not on PATH, and this suite needs it (see C27-R-daemon-crash-flake); a suite that cannot run has NOT passed" >&2; exit 1; }
R=$(cd "$(dirname "$0")/../.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
T=$(mktemp -d); cd "$T"
PID=; trap '[ -n "$PID" ] && kill $PID; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
n=0
# retry DIR WS LANDCMD...: land, put the workspace's marker back, land again
retry() {
  d=$1; ws=$2; shift 2; n=$((n + 1))
  cp $d/ws/$ws/.mochi/base base.saved; cp $d/ws/$ws/.mochi/reads reads.saved 2>/dev/null || : > reads.saved
  set +e; o1=$(cd $d && $M "$@"); c1=$?; set -e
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
cd L; $M init >/dev/null; $M snapshot --agent setup ../src >/dev/null; cd ..
SD=L; hook=nohook
(cd L && $M workspace new alice --base 1 >/dev/null && $M workspace new bob --base 1 >/dev/null &&
  $M workspace new carol --base 1 >/dev/null)
sed -i.bak 's/return 1/return 10/' L/ws/alice/lib.py; rm L/ws/alice/lib.py.bak
retry L alice land --intent "a ten" alice --json                 # retried at once
printf 'lib.py\nmain.py\n' > L/ws/bob/.mochi/reads; echo '# bob' >> L/ws/bob/main.py
retry L bob land bob --json                                       # stale, retried at once
# others land between the landing and its retry
sed -i.bak 's/return 2/return 30/' L/ws/carol/lib.py; rm L/ws/carol/lib.py.bak
landothers() { (cd L && echo '# x' >> ws/alice/main.py && $M land alice >/dev/null) || true; }
hook=landothers
retry L carol land --intent "c thirty" carol                      # conflicted, retried after alice landed again
hook=nohook
# a resolve, retried after main moved
(cd L && $M workspace new res --base head >/dev/null)
printf 'def a():\n    return 10\n\n\ndef b():\n    return 50\n' > L/ws/res/lib.py
hook=landothers
retry L res resolve F1 --workspace res --json
# the same content landed again from a new base is a new landing, not a retry
before=$(cd L && $M log | wc -l)
(cd L && $M land bob >/dev/null) || true
[ "$(cd L && $M log | wc -l)" -gt "$before" ] || fail "a landing on a new base was taken for a retry"
hook=nohook
cnt=$(cd L && $M log | wc -l)
echo "local retries: $n, none landed again, replies identical ($cnt changes)"

# a landing P4 rewrote (D17): main proved t0 meanwhile, the workspace proves it
# differently (P4 restores main's proof) and proves t1; its retry is recognised
mkdir P psrc
printf 'namespace D\n\ntheorem t0 : 0 = 0 := by\n  sorry\n\ntheorem t1 : 1 = 1 := by\n  sorry\n\nend D\n' > psrc/D.lean
(cd P && $M init >/dev/null && $M snapshot --agent setup ../psrc >/dev/null &&
  $M workspace new p1 --base 1 >/dev/null && $M workspace new p2 --base 1 >/dev/null)
p4proof() { python3 - "$1" "$2" "$3" <<'PY'
import sys
f, who, ts = sys.argv[1], sys.argv[2], sys.argv[3].split(",")
t = open(f).read()
for i in ts:
    t = t.replace(f"theorem t{i} : {i} = {i} := by\n  sorry", f"theorem t{i} : {i} = {i} := by\n  exact rfl -- {who}")
open(f, "w").write(t)
PY
}
p4proof P/ws/p1/D.lean p1 0
(cd P && $M land --intent "p1 t0" p1 >/dev/null)
mkdir -p P4R && cp -R P/.mochi P4R/.mochi                      # the store before p2, for the remote case
p4proof P/ws/p2/D.lean p2 0,1
SD=P; hook=nohook
retry P p2 land --intent "p2 proofs" p2 --json
case "$o1" in *'"p4_dropped":[]'*) fail "P4 did not rewrite the landing (the test needs it to)";; esac
grep -q 'exact rfl -- p1' P/ws/p2/D.lean 2>/dev/null || (cd P && $M show D.lean | grep -q 'exact rfl -- p1') || fail "P4 did not keep main's proof"
echo "P4 retry: ok"

# remotely, through mochid
mkdir S C; cp -R L/.mochi S/.mochi; SD=S
PORT=$((20000 + $$ % 20000)); URL=http://127.0.0.1:$PORT
if [ -n "$DAEMON" ]; then
  (cd "$T/S" && exec "$B/mochid" serve --port $PORT) > inetd.log 2>&1 & PID=$!
else
  python3 "$R/tools/remote/inetd.py" "$B/mochid" "$T/S" $PORT > inetd.log 2>&1 & PID=$!
fi
for i in $(seq 50); do grep -q ready inetd.log 2>/dev/null && break; sleep 0.1; done
(cd C && $M workspace new dave --base head --remote $URL >/dev/null)
echo '# dave' >> C/ws/dave/main.py
retry C dave land dave --json --remote $URL
echo "remote retry: ok"
# a landing P4 rewrote, retried through mochid (D17)
kill $PID; PID=
SD=P4R; PORT=$((PORT + 1)); URL=http://127.0.0.1:$PORT
if [ -n "$DAEMON" ]; then
  (cd "$T/P4R" && exec "$B/mochid" serve --port $PORT) > inetd2.log 2>&1 & PID=$!
else
  python3 "$R/tools/remote/inetd.py" "$B/mochid" "$T/P4R" $PORT > inetd2.log 2>&1 & PID=$!
fi
for i in $(seq 50); do grep -q ready inetd2.log 2>/dev/null && break; sleep 0.1; done
mkdir C2; (cd C2 && $M workspace new q --base 1 --remote $URL >/dev/null)
p4proof C2/ws/q/D.lean q 0,1
retry C2 q land --intent "q proofs" q --json --remote $URL
case "$o1" in *'"p4_dropped":[]'*) fail "remote: P4 did not rewrite the landing";; esac
echo "remote P4 retry: ok"
echo PASS
