#!/bin/sh
# Relink the real CLI with a private curl fixture on the worker's fixed PATH.
# No runtime switch can redirect an installed client to an untrusted server.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
cd "$root/spec"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
cc -O2 "$root/tools/site/mochid/client-pack.c" -o "$t/pack"
sed -e 's/return 60000;/return 5000;/' -e 's|PATH=/usr/bin:/bin:/run/current-system/sw/bin:%s/.elan/bin|PATH=%s/feed:/usr/bin:/bin:/run/current-system/sw/bin|' c/mochi_dispatch.c >"$t/dispatch.c"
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
  https://mochi.kirancodes.me/dl/current)
    if [ -e "$HOME/hang" ]; then exec sleep 60; fi
    cat "$HOME/feed/current" ;;
  https://mochi.kirancodes.me/dl/v*/mochi-*.m1) cat "$HOME/feed/index" ;;
  https://mochi.kirancodes.me/dl/v*/packs/mochi-*/*.gz)
    test "${1##*/}" = "$(cat "$HOME/feed/id").gz" || exit 22
    if [ -e "$HOME/partial" ]; then echo truncated >"$out"; exit 18; fi
    cp "$HOME/feed/asset.gz" "$out" ;;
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
  "$HOME/pack" "$feed/asset" >"$feed/pages"
  gzip -nc "$feed/pages" >"$feed/asset.gz"
  sha "$feed/asset.gz" >"$feed/id"
  echo "$(sha "$feed/asset") $(cat "$feed/id") - -" >"$feed/index"
}
sha() {
  if command -v sha256sum >/dev/null; then sha256sum "$1"
  else shasum -a 256 "$1"; fi | cut -d' ' -f1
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
"$client" version >/dev/null
test ! -e "$HOME/requests"
touch "$HOME/partial"
MOCHI_AUTO_UPGRADE=0 "$client" --help >/dev/null 2>err
grep -q 'curl 18' err
test ! -e "$HOME/probes"
# The same failure must never dispatch below a known floor.
echo "$((V+1)) $B" >"$feed/current"
if "$client" --help >out 2>err; then exit 1; fi
test ! -s out
grep -q "server requires $((V+1))" err
rm "$HOME/partial"
offer "$B"
echo bad >>"$feed/asset.gz"
"$client" --help >/dev/null 2>err
grep -q 'compressed SHA-256 mismatch' err
offer "$B"
echo "$(sha "$HOME/client") $(cat "$feed/id") - -" >"$feed/index"
"$client" --help >/dev/null 2>err
grep -q 'SHA-256 mismatch' err
test ! -e "$HOME/probes"
offer "$B" "$((V+1))"
"$client" --help >/dev/null 2>err
grep -q 'protocol/build mismatch' err
test -s "$HOME/probes"
echo "$V $((B+1))" >"$feed/current"
"$client" --help >/dev/null 2>err
grep -q 'protocol/build mismatch' err
cmp "$HOME/client" "$client"
test ! -e "$HOME/runs"
# The fake transfer ignores curl deadlines. The launcher must still stop it.
touch "$HOME/hang"
start=$(date +%s)
if "$client" --help >out 2>err; then exit 1; fi
test "$(( $(date +%s) - start ))" -lt 10
grep -q 'exceeded 5000 ms' err
test ! -s out
rm "$HOME/hang"
# Hold the first probe while two more commands arrive, one in the other slot.
offer "$B"
host=$HOME/mochi-host/bin/mochi
cp "$HOME/client" "$host"
: >"$HOME/requests"
touch "$HOME/pause-$B"
call slow "$B" &
pid=$!
for i in $(seq 1 70); do [ ! -e "$HOME/waiting" ] || break; sleep .05; done
test -e "$HOME/waiting"
call fast "$B" &
second=$!
(client=$host; call host "$B") &
third=$!
for i in $(seq 1 55); do [ "$(grep -c '/current$' "$HOME/requests")" = 3 ] && break; sleep .05; done
test "$(grep -c '/current$' "$HOME/requests")" = 3
rm "$HOME/pause-$B"
wait "$pid"; wait "$second"; wait "$third"
cmp "$feed/asset" "$client"
cmp "$feed/asset" "$host"
test "$(wc -l <"$HOME/runs")" -eq 3
test "$(grep -c '\.gz$' "$HOME/requests")" = 1
if [ -d /run/current-system ]; then grep -q -- '-nix.m1$' "$HOME/requests"; fi
# An aliased HOME is legitimate. Links underneath it are not.
mkdir -p "$HOME/linked/.local"
ln -s "$HOME/.local/bin" "$HOME/linked/.local/bin"
ln -s "$HOME" "$HOME/alias"
client=$HOME/.local/bin/mochi
cp "$HOME/client" "$client"
HOME="$HOME/linked" "$client" --help >/dev/null
cmp "$HOME/client" "$client"
HOME="$HOME/alias" call aliased "$B"
cmp "$feed/asset" "$client"
# Exercise the release script's real index with a multi-page basis.
# Removing the full pack makes an unintended second download visible.
if [ "$(uname -s)" = Linux ]; then
  platform=linux-$(uname -m)
  [ "$platform" != linux-aarch64 ] || platform=linux-arm64
  if [ -d /run/current-system ]; then platform=$platform-nix; fi
  export WWW="$HOME/www"
  site=$WWW/dl/v$V
  mkdir -p "$site"
  entry=mochi-$platform
  echo "$V $B" >"$WWW/dl/current"
  cp "$feed/asset" old
  awk 'BEGIN {for(i=0;i<2000;i++)print "# existing client page",i}' >>old
  cp old "$site/$entry"
  sed 's/page 127$/page one-two-seven/' old >new
  sh "$root/tools/site/mochid/publish-clients.sh" --add "$platform" "$V" <new
  read -r target full prior delta <"$site/$entry.m1"
  test "$prior" = "$(sha old)"
  test "$target" = "$(sha new)"
  rm "$site/packs/$entry/$full.gz"
  "$HOME/client" upgrade --remote "file://$WWW" --output "$PWD/old"
  cmp old new
fi
echo "automatic client updates passed"
