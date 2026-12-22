#!/bin/sh
# Exercise a numbered client against the official feed with an isolated HOME.
set -eu
bin=$1
test "$("$bin" version --build)" -gt 0
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export HOME="$(cd "$tmp" && pwd -P)" MOCHI_TELEMETRY=0
mkdir -p "$HOME/.local/bin"
client=$HOME/.local/bin/mochi
cp "$bin" "$client"
cd "$HOME"
"$client" version >/dev/null
MOCHI_AUTO_UPGRADE=0 "$client" status >/dev/null
test ! -e "$client.last-check"
MOCHI_AUTO_UPGRADE=1 "$client" status >/dev/null
for i in $(seq 1 100); do
  test ! -s "$client.last-check" || break
  sleep .1
done
test -s "$client.last-check"
stamp=$(cat "$client.last-check")
MOCHI_AUTO_UPGRADE=1 "$client" status >/dev/null
test "$stamp" = "$(cat "$client.last-check")"
echo 'automatic check, opt-out and cooldown OK'


# The AWS home is a symlink. Links inside it must still disable updates.
root=$HOME
mkdir -p "$root/physical/.local/bin" "$root/linked/.local"
ln -s "$root/physical" "$root/alias"
ln -s "$root/physical/.local/bin" "$root/linked/.local/bin"
cp "$client" "$root/physical/.local/bin/mochi"
export MOCHI_AUTO_UPGRADE=1
HOME="$root/linked" "$root/linked/.local/bin/mochi" --check-release
test ! -e "$root/physical/.local/bin/mochi.last-check"
HOME="$root/alias" "$root/alias/.local/bin/mochi" --check-release
test -s "$root/physical/.local/bin/mochi.last-check"
echo 'aliased HOME accepted, linked bin rejected'
