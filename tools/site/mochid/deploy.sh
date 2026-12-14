#!/bin/sh
# Deploy the box from Mochi's head and publish a client for every platform (run on the MBP).
# 1. deploy-from-mochi.sh on the box: build, install, restart, and publish the linux client
#    and the source under https://mochi.kirancodes.me/dl/ (publish-clients.sh).
# 2. Build the macOS client from that published source here and add it (publish-clients.sh --add).
# 3. Upgrade this machine's mochi (the one on PATH) with it.
# After this, every client gets the deployed protocol with `mochi upgrade` (agents with
# MOCHI_AUTO_UPGRADE=1 get it on their first refused command). Env: MOCHI_HOST (ssh host),
# URL, MOCHI_LAKE_SEED (a spec/.lake to start the build from).
set -e
URL=${URL:-https://mochi.kirancodes.me}
# the machine behind the URL, for ssh (it moves; the URL does not): MOCHI_HOST
BOX=${MOCHI_HOST:?set MOCHI_HOST to the ssh host serving $URL}
P=/srv/mochid-src/tools/site/mochid
ssh "$BOX" sh $P/deploy-from-mochi.sh
# an older deploy-from-mochi.sh (the one this deploy replaced) did not publish: do it now
curl -sf "$URL/dl/version" >/dev/null || ssh "$BOX" sh $P/publish-clients.sh
V=$(curl -sf "$URL/dl/version")
plat=$(uname -s | tr A-Z a-z)-$(uname -m)
[ "$plat" = darwin-arm64 ] || { echo "deploy.sh: no client build for $plat here; published protocol $V"; exit 0; }
B=$(curl -sf "$URL/dl/v$V/head")
case "$B" in ''|0|*[!0-9]*) echo "deploy.sh: missing deployed build number" >&2; exit 1;; esac
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
curl -sf "$URL/dl/v$V/src.tar.gz" -o "$T/src.tar.gz"
[ "$(shasum -a 256 "$T/src.tar.gz" | cut -d' ' -f1)" = "$(curl -sf "$URL/dl/v$V/src.tar.gz.sha256" | cut -d' ' -f1)" ] ||
  { echo "deploy.sh: src.tar.gz does not match its hash" >&2; exit 1; }
mkdir "$T/src" && tar xzf "$T/src.tar.gz" -C "$T/src"
SEED=${MOCHI_LAKE_SEED:-$HOME/Documents/code/mochi-client/spec/.lake}
[ ! -d "$SEED" ] || cp -c -R "$SEED" "$T/src/spec/.lake"
NEW=$T/src/spec/.lake/build/bin/mochi
# Require an executable produced from this deployment's source.
rm -f "$NEW"
(cd "$T/src/spec" && lake build mochi)
[ "$("$NEW" version)" = "mochi protocol $V" ] || { echo "deploy.sh: the macOS build is not protocol $V" >&2; exit 1; }
[ "$("$NEW" version --build)" = "$B" ] || { echo "deploy.sh: the macOS client is not deployed build $B" >&2; exit 1; }
[ "$(curl -sf "$URL/dl/version")" = "$V" ] && [ "$(curl -sf "$URL/dl/v$V/head")" = "$B" ] ||
  { echo "deploy.sh: the deployment changed during the macOS build; deploy again" >&2; exit 1; }
ssh "$BOX" sh $P/publish-clients.sh --add "$plat" "$V" < "$NEW"
if old=$(command -v mochi); then "$NEW" upgrade --remote "$URL" --output "$(realpath "$old")" --force; fi
echo "deployed protocol $V; clients: mochi upgrade (or MOCHI_AUTO_UPGRADE=1)"
