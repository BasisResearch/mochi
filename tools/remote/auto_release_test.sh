#!/bin/sh
# Relink the real CLI with a private curl fixture on the worker's fixed PATH.
# No runtime switch can redirect an installed client to an untrusted server.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root/spec"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
sed 's|PATH=/usr/bin:/bin:/run/current-system/sw/bin:%s/.elan/bin|PATH=%s/feed:/usr/bin:/bin:/run/current-system/sw/bin|' c/mochi_dispatch.c >"$t/dispatch.c"
cc -c "$t/dispatch.c" -o "$t/dispatch.o"
sed "s|^\".*/c/mochi_dispatch.o\"$|\"$t/dispatch.o\"|" .lake/build/bin/mochi.rsp >"$t/link.rsp"
grep -Fq "$t/dispatch.o" "$t/link.rsp"
lake env leanc -o "$t/client" "@$t/link.rsp"
# Drive both installation paths from an existing workspace.
export HOME="$(cd "$t" && pwd -P)" MOCHI_TELEMETRY=0 MOCHI_REMOTE=http://invalid.invalid
unset MOCHI_AUTO_UPGRADE MOCHI_CHECKED_PID
mkdir -p "$HOME/feed" "$HOME/.local/bin" "$HOME/mochi-host/bin" "$HOME/work/.mochi"
cd "$HOME/work"
echo "$MOCHI_REMOTE" >.mochi/remote
V=$("$HOME/client" version | sed -n 's/mochi protocol //p')
B=$(( $("$HOME/client" version --build) + 1 ))
feed=$HOME/feed
cat >"$feed/curl" <<'EOF'
#!/bin/sh
set -eu
test "$PWD" = / && test -z "${MOCHI_REMOTE:-}" || exit 1
out=
while [ "$#" -gt 1 ]; do
  if [ "$1" = -o ]; then out=$2; shift; fi
  shift
done
echo "$1" >>"$HOME/requests"
case "$1" in
  https://mochi.kirancodes.me/dl/current) cat "$HOME/feed/current" ;;
  https://mochi.kirancodes.me/dl/v*/mochi-*.sha256) cat "$HOME/feed/hash" ;;
  https://mochi.kirancodes.me/dl/v*/mochi-*)
    if [ -e "$HOME/partial" ]; then echo truncated >"$out"; exit 18; fi
    cp "$HOME/feed/asset" "$out" ;;
  *) exit 1 ;;
esac
EOF
chmod +x "$feed/curl"
offer() {
  echo "$V $1" >"$feed/current"
  cat >"$feed/asset" <<EOF
#!/bin/sh
if [ "\$1" = version ]; then
  echo probed >>"\$HOME/probes"
  if [ "\${2:-}" = --build ]; then echo "$1"; exit 0; fi
  if [ -f "\$HOME/pause-$1" ]; then
    touch "\$HOME/waiting"
    while [ -f "\$HOME/pause-$1" ]; do sleep .05; done
  fi
  echo "mochi protocol ${2:-$V}"
  exit 0
fi
echo "$1" >>"\$HOME/runs"
read -r input
echo "$1|\$PWD|\$#|\$1|\$2|\$input|\$MOCHI_REMOTE"
exit 37
EOF
  if command -v sha256sum >/dev/null; then sha256sum "$feed/asset"
  else shasum -a 256 "$feed/asset"; fi >"$feed/hash"
}
call() {
  rc=0
  echo payload | "$client" status 'two words' >"$HOME/$1" || rc=$?
  test "$rc" = 37
  test "$(cat "$HOME/$1")" = "$2|$PWD|2|status|two words|payload|$MOCHI_REMOTE"
}
client=$HOME/.local/bin/mochi
cp "$HOME/client" "$client"
offer "$B"
MOCHI_AUTO_UPGRADE=0 "$client" --help >/dev/null
"$client" version >/dev/null
test ! -e "$HOME/requests"
touch "$HOME/partial"
"$client" --help >/dev/null
rm "$HOME/partial"
test -s "$HOME/requests" && test ! -e "$HOME/probes"
echo bad >"$feed/hash"
"$client" --help >/dev/null
test ! -e "$HOME/probes"
offer "$B" "$((V+1))"
"$client" --help >/dev/null
test -s "$HOME/probes"
echo "$V $((B+1))" >"$feed/current"
"$client" --help >/dev/null
cmp "$HOME/client" "$client"
test ! -e "$HOME/runs"
# The earlier command has staged its candidate. Publish the newer one first.
offer "$B"
touch "$HOME/pause-$B"
call slow "$((B+1))" &
pid=$!
for i in $(seq 1 200); do [ ! -e "$HOME/waiting" ] || break; sleep .05; done
test -e "$HOME/waiting"
offer "$((B+1))"
call fast "$((B+1))"
rm "$HOME/pause-$B"
wait "$pid"
cmp "$feed/asset" "$client"
test "$(wc -l <"$HOME/runs")" -eq 2
client=$HOME/mochi-host/bin/mochi
cp "$HOME/client" "$client"
offer "$B"
call host "$B"
cmp "$feed/asset" "$client"
if [ -d /run/current-system ]; then grep -q -- '-nix.sha256$' "$HOME/requests"; fi
# An aliased home is legitimate. A link under it must not redirect an update.
mkdir -p "$HOME/linked/.local"
ln -s "$HOME/.local/bin" "$HOME/linked/.local/bin"
ln -s "$HOME" "$HOME/alias"
client=$HOME/.local/bin/mochi
cp "$HOME/client" "$client"
HOME="$HOME/linked" "$client" --help >/dev/null
cmp "$HOME/client" "$client"
HOME="$HOME/alias" call aliased "$B"
cmp "$feed/asset" "$client"
echo "automatic client updates passed"
