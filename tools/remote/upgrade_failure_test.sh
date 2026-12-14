#!/bin/sh
# Process/loader failures, checked native fallback, and the human bootstrap.
# The tiny source fixture uses a fake compiler to test shell control, not proofs.
set -eu
R=$(cd "$(dirname "$0")/../.." && pwd)
M=${MOCHI:-$R/spec/.lake/build/bin/mochi}
PYTHON=${PYTHON:-python3}
T=$(mktemp -d)
PID=
trap 'if [ -n "$PID" ]; then kill "$PID" 2>/dev/null || :; wait "$PID" 2>/dev/null || :; fi; rm -rf "$T"' EXIT
unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHI_LAKE_SEED
fail() { echo "FAIL: $*"; exit 1; }
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d ' ' -f 1; }
cd "$T"
V=$("$M" version | sed -n 's/^mochi protocol //p')
B=$(( $("$M" version --build) + 1 ))
OS=$(uname -s | tr 'A-Z' 'a-z'); ARCH=$(uname -m); [ "$ARCH" != aarch64 ] || ARCH=arm64
P=www/dl/v$V/mochi-$OS-$ARCH
mkdir -p "$(dirname "$P")" source/spec fake
echo "$V" >www/dl/version
echo "$B" >www/dl/v$V/head
publish() {
  cat >"$P" <<EOF
#!/bin/sh
if [ "\$*" = 'version --build' ]; then echo '$2'; else echo 'mochi protocol $1'; fi
EOF
  echo "$(sha "$P")  mochi-$OS-$ARCH" >"$P.sha256"
}
publish "$V" "$B"
cp "$P" native
chmod +x native
export NATIVE_FIXTURE=$T/native BUILD_MARK=$T/built
cat >fake/lake <<'EOF'
#!/bin/sh
[ "$*" = 'build mochi' ] || exit 2
[ "$LEAN_NUM_THREADS" = 6 ] || exit 3
echo built >>"$BUILD_MARK"
mkdir -p .lake/build/bin
cp "$NATIVE_FIXTURE" .lake/build/bin/mochi
EOF
chmod +x fake/lake
tar czf www/dl/v$V/src.tar.gz -C source .
echo "$(sha www/dl/v$V/src.tar.gz)  src.tar.gz" >www/dl/v$V/src.tar.gz.sha256
"$PYTHON" -u -m http.server 0 --bind 127.0.0.1 --directory www >server.log 2>&1 & PID=$!
for i in $(seq 100); do grep -q 'Serving HTTP' server.log && break; sleep .1; done
grep -q 'Serving HTTP' server.log || fail "fixture server did not start: $(cat server.log)"
PORT=$(sed -n 's/.* port \([0-9][0-9]*\) .*/\1/p' server.log)
[ -n "$PORT" ] || fail 'fixture server did not report its port'
URL=http://127.0.0.1:$PORT
reject() {
  echo unchanged >out
  set +e
  "$M" upgrade --remote "$URL" --output "$T/out" >log 2>&1
  code=$?
  set -e
  [ "$code" = 1 ] && [ "$(cat out)" = unchanged ] || fail "rejected upgrade changed destination: $(cat log)"
  grep -q "$1" log || fail "wrong diagnostic: $(cat log)"
}
# A corrupt candidate is not executed, and mismatches name the actual check.
printf '#!/bin/sh\ntouch "%s"\n' "$T/executed" >"$P"
reject 'SHA-256 mismatch'
[ ! -e executed ] || fail 'ran a hash-mismatching download'
publish "$((V+1))" "$B"; reject 'protocol/build mismatch'
publish "$V" "$((B+1))"; reject 'protocol/build mismatch'
# Intact downloaded bytes can still be unexecutable (the NixOS loader case).
printf '#!/bin/sh\necho "loader cannot run generic Linux" >&2\nexit 127\n' >"$P"
echo "$(sha "$P")  mochi-$OS-$ARCH" >"$P.sha256"
PATH="$T/fake:$PATH" "$M" upgrade --remote "$URL" --output "$T/out" >log 2>&1 || fail "native fallback: $(cat log)"
grep -q 'exited 127: loader cannot run generic Linux' log || fail 'discarded loader error'
cmp native out || fail 'did not install checked native candidate'
[ "$(wc -l <built)" = 1 ] || fail 'native fallback did not build exactly once'
echo wrong >www/dl/v$V/src.tar.gz.sha256
reject 'does not match its published hash'
echo "$(sha www/dl/v$V/src.tar.gz)  src.tar.gz" >www/dl/v$V/src.tar.gz.sha256
# A source fallback must still pass the original protocol/build acceptance.
publish "$((V+1))" "$B"
cp "$P" wrong-native
chmod +x wrong-native
printf '#!/bin/sh\necho "loader cannot run generic Linux" >&2\nexit 127\n' >"$P"
echo "$(sha "$P")  mochi-$OS-$ARCH" >"$P.sha256"
PATH="$T/fake:$PATH" NATIVE_FIXTURE=$T/wrong-native reject 'protocol/build mismatch'
# Bootstrap uses the same platform asset and supports a native-only machine.
MOCHI_INSTALL_URL=$URL PATH="$T/fake:$PATH" sh "$R/tools/site/mochid/install-client.sh" "$T/human/mochi" >log 2>&1 || fail "installer fallback: $(cat log)"
cmp native human/mochi || fail 'installer fallback bytes differ'
publish "$V" "$B"
MOCHI_INSTALL_URL=$URL sh "$R/tools/site/mochid/install-client.sh" "$T/human/mochi" >log 2>&1 || fail "installer binary: $(cat log)"
cmp native human/mochi || fail 'installer binary bytes differ'
for mismatch in protocol build; do
  if [ "$mismatch" = protocol ]; then publish "$((V+1))" "$B"
  else publish "$V" "$((B+1))"; fi
  set +e
  MOCHI_INSTALL_URL=$URL sh "$R/tools/site/mochid/install-client.sh" "$T/human/mochi" >log 2>&1
  code=$?
  set -e
  [ "$code" != 0 ] && cmp native human/mochi || fail "installer accepted wrong $mismatch"
done
publish "$V" "$B"
echo wrong >"$P.sha256"
set +e
MOCHI_INSTALL_URL=$URL sh "$R/tools/site/mochid/install-client.sh" "$T/human/mochi" >log 2>&1
code=$?
set -e
[ "$code" != 0 ] && cmp native human/mochi || fail 'installer replaced destination after bad hash'
mkdir -p source/spec/.lake/build/bin source/tools/site/mochid
cp native source/spec/.lake/build/bin/mochi
ln -s "$R/tools/site/mochid/install-client.sh" source/tools/site/mochid/install-client.sh
WWW=$T/published sh "$R/tools/site/mochid/publish-clients.sh" "$T/source" >log 2>&1 || fail "publish installer: $(cat log)"
cmp "$R/tools/site/mochid/install-client.sh" published/dl/install.sh || fail 'installer not published at stable URL'
"$M" --help >help
grep -q 'curl -fsSL https://mochi.kirancodes.me/dl/install.sh | sh' help || fail 'help has no human install line'
grep -q 'curl -fsSL https://mochi.kirancodes.me/dl/install.sh | sh' "$R/README.md" || fail 'README has no human install line'
echo 'upgrade failures/native fallback/human install: PASS'
