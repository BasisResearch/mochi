#!/bin/sh
# Human bootstrap; no store, root access, shell-profile edits or Git required.
set -eu
echo 'Mochi reports anonymous command timings and peak memory. Disable with MOCHI_TELEMETRY=0.' >&2
URL=${MOCHI_INSTALL_URL:-https://mochi.kirancodes.me}
URL=${URL%/}
DEST=${1:-$HOME/.local/bin/mochi}
[ "$#" -le 1 ] || { echo 'usage: install-client.sh [DESTINATION]' >&2; exit 2; }
T=$(mktemp -d)
STAGED=
trap 'rm -rf "$T"; [ -z "$STAGED" ] || rm -f "$STAGED"' EXIT
fail() { echo "mochi install: $*" >&2; exit 1; }
fetch() { curl -fsSL "$1" -o "$2"; }
hash() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum "$1"
  else shasum -a 256 "$1"; fi | cut -d ' ' -f 1
}
checked_fetch() {
  fetch "$1" "$2" || return 1
  fetch "$1.sha256" "$2.sha256" || fail "cannot fetch $1.sha256"
  expected=$(cut -d ' ' -f 1 <"$2.sha256" | tr 'A-F' 'a-f')
  [ "$(hash "$2")" = "$expected" ] || fail "SHA-256 mismatch for $1; destination unchanged"
}
fetch "$URL/dl/version" "$T/version" || fail 'cannot fetch published version'
V=$(tr -d '\r\n' <"$T/version")
case "$V" in ''|*[!0-9]*) fail 'invalid published version';; esac
BASE=$URL/dl/v$V
B=
if fetch "$BASE/head" "$T/head"; then
  B=$(tr -d '\r\n' <"$T/head")
  case "$B" in ''|*[!0-9]*) fail 'invalid published build';; esac
fi
OS=$(uname -s | tr 'A-Z' 'a-z')
ARCH=$(uname -m)
[ "$ARCH" != aarch64 ] || ARCH=arm64
BIN=$T/mochi
NATIVE=false
if { [ "$OS" = linux ] && [ -d /run/current-system ] &&
     checked_fetch "$BASE/mochi-$OS-$ARCH-nix" "$BIN"; } ||
   checked_fetch "$BASE/mochi-$OS-$ARCH" "$BIN"; then
  chmod +x "$BIN"
  if ! "$BIN" version >"$T/reported" 2>"$T/run.err"; then
    echo "mochi install: published client cannot run: $(cat "$T/run.err")" >&2
    NATIVE=true
  fi
else
  NATIVE=true
fi
if [ "$NATIVE" = true ]; then
  command -v lake >/dev/null 2>&1 || fail 'native build needs Lean (lake) and a C compiler; destination unchanged'
  checked_fetch "$BASE/src.tar.gz" "$T/src.tar.gz" || fail 'no published source; destination unchanged'
  mkdir "$T/src"
  tar xzf "$T/src.tar.gz" -C "$T/src"
  echo 'mochi install: building the hash-checked source for this system (6 threads)' >&2
  (cd "$T/src/spec" && LEAN_NUM_THREADS=6 nice lake build mochi) >&2 || fail 'native build failed; destination unchanged'
  BIN=$T/src/spec/.lake/build/bin/mochi
  "$BIN" version >"$T/reported" 2>"$T/run.err" || fail "native client cannot run: $(cat "$T/run.err")"
fi
[ "$(cat "$T/reported")" = "mochi protocol $V" ] || fail 'protocol mismatch; destination unchanged'
if [ -n "$B" ]; then
  "$BIN" version --build >"$T/reported-build" 2>"$T/run.err" || fail "client cannot report its build: $(cat "$T/run.err")"
  [ "$(cat "$T/reported-build")" = "$B" ] || fail 'build mismatch; destination unchanged'
fi
mkdir -p "$(dirname "$DEST")"
STAGED=$DEST.install-$$
cp "$BIN" "$STAGED"
chmod 755 "$STAGED"
mv -f "$STAGED" "$DEST"
STAGED=
echo "installed mochi protocol $V${B:+, build $B}: $DEST"
