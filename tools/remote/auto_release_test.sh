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

