#!/bin/sh
# End-to-end check of client upgrades (docs/mochid.md, "Client upgrades"), against a
# stand-in remote one protocol version newer than this client: it serves dl/ (what
# publish-clients.sh publishes) and refuses every request, in this client's version byte
# with the "upgrade your mochi client" text (a newer mochid) or in its own newer version
# byte (a remote from before replies were versioned). Its published "client" is a script
# that speaks the newer protocol and records the commands it runs.
# Checks: `mochi upgrade` installs a published client only if its hash and its
# `mochi version` match; a refused command prints the exact upgrade command and leaves
# the client alone; with MOCHI_AUTO_UPGRADE=1 it upgrades and runs the same command again
# (search, clone, land) with the new client, once; an up-to-date client is left alone; and
# with no published binary, the client is built from the published source (SOURCE=0 skips).
# Usage: tools/remote/upgrade_test.sh   (after `lake build mochi`)
set -e
R=$(cd "$(dirname "$0")/../.." && pwd); M=$R/spec/.lake/build/bin/mochi
T=$(mktemp -d); cd "$T"
PID=; trap '[ -n "$PID" ] && { kill $PID; wait $PID; } 2>/dev/null || :; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }
V=$($M version | sed -n 's/^mochi protocol \([0-9]*\)$/\1/p'); N=$((V + 1))
[ -n "$V" ] || fail "mochi version: $($M version)"
arch=$(uname -m); [ "$arch" = aarch64 ] && arch=arm64
PLAT=$(uname -s | tr A-Z a-z)-$arch
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
mkdir -p www/dl/v$N bin
publish() { # publish VERSION-IT-SAYS [DIR-VERSION [BUILD-IT-SAYS]]: a stand-in client in dl/vDIR
  d=www/dl/v${2:-$N}; mkdir -p $d
  cat > $d/mochi-$PLAT <<S
#!/bin/sh
if [ "\$1 \$2" = "version --build" ]; then echo "${3:-0}"; exit 0; fi
if [ "\$1" = version ]; then echo "mochi protocol $1"; exit 0; fi
echo "\${MOCHI_UPGRADED:-} \$(pwd) \$*" >> $T/ran
S
  echo "$(sha $d/mochi-$PLAT)  mochi-$PLAT" > $d/mochi-$PLAT.sha256
}
publish $N; echo $N > www/dl/version
echo fail > mode
python3 -c '
import http.server, sys, os
os.chdir(sys.argv[2])
def enat(n):
    out = []
    while n >= 128: out.append(n % 128 + 128); n //= 128
    return bytes(out + [n])
class H(http.server.SimpleHTTPRequestHandler):
    def do_POST(self):
        self.rfile.read(int(self.headers.get("Content-Length", 0)))
        v, n = int(sys.argv[3]), int(sys.argv[3]) + 1
        if open("../mode").read().strip() == "fail":
            m = "this mochi client speaks protocol version %d and the remote %d: upgrade your mochi client\n" % (v, n)
            b = bytes([v]) + enat(2) + enat(len(m)) + b"".join(enat(ord(c)) for c in m)
        else:
            b = bytes([n, 0, 0])
        self.send_response(200); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    def log_message(self, *a): pass
print("ready", flush=True)
http.server.ThreadingHTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
' $PORT "$T/www" $V > srv.log 2>&1 & PID=$!
for i in $(seq 100); do grep -q ready srv.log 2>/dev/null && break; sleep 0.1; done

# 1. mochi upgrade --output: the published client, checked
$M upgrade --remote $URL --output "$T/out" > o.txt || fail "upgrade --output: $(cat o.txt)"
[ "$("$T/out" version)" = "mochi protocol $N" ] || fail "the installed client is not protocol $N"
[ -x "$T/out" ] || fail "the installed client is not executable"
# 2. a refused command names the exact command, and changes nothing
cp $M bin/mochi
set +e; o=$(bin/mochi search x --remote $URL 2>&1); rc=$?; set -e
[ $rc = 1 ] || fail "refused search exit $rc: $o"
case "$o" in *"upgrade your mochi client"*"run: mochi upgrade --remote $URL"*) ;; *) fail "no upgrade command: $o" ;; esac
cmp -s $M bin/mochi || fail "a refused command without MOCHI_AUTO_UPGRADE changed the client"
[ ! -e ran ] || fail "the new client ran"
# 3. MOCHI_AUTO_UPGRADE=1: upgrade, then the same command, once, by the new client
for mode in fail newbyte; do
  echo $mode > mode; cp $M bin/mochi; rm -f ran
  MOCHI_AUTO_UPGRADE=1 bin/mochi search x --remote $URL > o.txt 2>&1 || fail "auto upgrade ($mode): $(cat o.txt)"
  [ "$(bin/mochi version)" = "mochi protocol $N" ] || fail "auto upgrade ($mode) did not install the new client"
  [ "$(cat ran)" = "1 $T search x --remote $URL" ] || fail "auto upgrade ($mode) ran: $(cat ran)"
done
echo fail > mode
# clone (from another directory, into a new one) and land run again where they were started
cp $M bin/mochi; rm -f ran; mkdir c && cd c
MOCHI_AUTO_UPGRADE=1 ../bin/mochi clone $URL st > ../o.txt 2>&1 || fail "auto upgrade clone: $(cat ../o.txt)"
cd ..
[ "$(cat ran)" = "1 $T/c clone $URL st" ] || fail "auto upgrade clone ran: $(cat ran)"
[ ! -e c/st ] || fail "the refused clone left c/st"
cp $M bin/mochi; rm -f ran; mkdir -p w/ws && printf 'x\n' > w/ws/f
(cd w && MOCHI_AUTO_UPGRADE=1 ../bin/mochi land ws --remote $URL) > o.txt 2>&1 || fail "auto upgrade land: $(cat o.txt)"
[ "$(cat ran)" = "1 $T/w land ws --remote $URL" ] || fail "auto upgrade land ran: $(cat ran)"
# a new client that is refused too does not upgrade again
cp $M bin/mochi; rm -f ran
set +e; MOCHI_AUTO_UPGRADE=1 MOCHI_UPGRADED=1 bin/mochi search x --remote $URL > o.txt 2>&1; rc=$?; set -e
[ $rc = 1 ] && cmp -s $M bin/mochi || fail "MOCHI_UPGRADED did not stop a second upgrade"
echo "refusals: the exact command, or (MOCHI_AUTO_UPGRADE=1) upgrade and run again: ok"
# 4. a client that fails its check is not installed
cp www/dl/v$N/mochi-$PLAT.sha256 good.sha
echo "0000  mochi-$PLAT" > www/dl/v$N/mochi-$PLAT.sha256
set +e; o=$(bin/mochi upgrade --remote $URL --output "$T/bad" 2>&1); rc=$?; set -e
[ $rc = 1 ] && [ ! -e "$T/bad" ] || fail "a client with the wrong hash was installed: $o"
case "$o" in *"failed its check"*) ;; *) fail "wrong hash: $o" ;; esac
publish $((N + 4))
set +e; o=$(bin/mochi upgrade --remote $URL --output "$T/bad" 2>&1); rc=$?; set -e
[ $rc = 1 ] && [ ! -e "$T/bad" ] || fail "a client of the wrong protocol was installed: $o"
publish $N
# 5. up to date: nothing to do
echo $V > www/dl/version
o=$(bin/mochi upgrade --remote $URL) && cmp -s $M bin/mochi || fail "an up-to-date client was changed"
case "$o" in *"up to date"*) ;; *) fail "up to date: $o" ;; esac
set +e; o=$(bin/mochi upgrade --remote http://127.0.0.1:1 2>&1); rc=$?; set -e
[ $rc = 1 ] || fail "unreachable remote exit $rc"
echo "checks: wrong hash, wrong protocol, up to date, unreachable: ok"
# 5b. the same protocol, a newer published build (client-side changes): fetched; the same
# build or an older one: up to date; a client that says another build than published: refused
B0=$(bin/mochi version --build); [ -n "$B0" ] || fail "mochi version --build"
echo $V > www/dl/version
publish $V $V $((B0 + 5)); echo $((B0 + 5)) > www/dl/v$V/head
o=$(bin/mochi upgrade --remote $URL --output "$T/b1" 2>&1) && cmp -s www/dl/v$V/mochi-$PLAT "$T/b1" ||
  fail "a newer build of the same protocol was not installed: $o"
publish $V $V $((B0 + 4))
set +e; o=$(bin/mochi upgrade --remote $URL --output "$T/b2" 2>&1); rc=$?; set -e
[ $rc = 1 ] && [ ! -e "$T/b2" ] || fail "a client saying another build than published was installed: $o"
cp $M bin/mochi; publish $V $V $((B0 + 5))
bin/mochi upgrade --remote $URL > o.txt 2>&1 && [ "$(bin/mochi version --build)" = $((B0 + 5)) ] ||
  fail "upgrade did not replace this client with the newer build: $(cat o.txt)"
cp $M bin/mochi; echo $B0 > www/dl/v$V/head
o=$(bin/mochi upgrade --remote $URL) && cmp -s $M bin/mochi || fail "the same build was replaced: $o"
case "$o" in *"up to date"*) ;; *) fail "same build: $o" ;; esac
rm -rf www/dl/v$V
echo "builds: a newer build of the same protocol is fetched, the same one is not: ok"
# 6. no published binary: build from the published source
if [ "${SOURCE:-1}" = 1 ]; then
  mkdir -p www/dl/v$V
  tar czf www/dl/v$V/src.tar.gz --exclude=.lake --exclude=.mochi --exclude=__pycache__ -C "$R" .
  echo "$(sha www/dl/v$V/src.tar.gz)  src.tar.gz" > www/dl/v$V/src.tar.gz.sha256
  t0=$(date +%s)
  MOCHI_LAKE_SEED=$R/spec/.lake bin/mochi upgrade --remote $URL --force --output "$T/built" > o.txt 2>&1 ||
    fail "build from source: $(cat o.txt)"
  [ "$("$T/built" version)" = "mochi protocol $V" ] || fail "the built client is not protocol $V"
  grep -q "publishes no mochi-$PLAT" o.txt || fail "no message about building: $(cat o.txt)"
  echo "build from the published source: ok ($(( $(date +%s) - t0 )) s)"
fi
echo PASS
