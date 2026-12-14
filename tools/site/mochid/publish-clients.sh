#!/bin/sh
# Publish mochi clients beside the forge, keyed by protocol version, for `mochi upgrade`
# (docs/mochid.md, "Client upgrades"). Run as root on the box.
#
#   publish-clients.sh [SRC]           the linux client built in SRC (default /srv/mochid-src),
#                                      SRC's source as src.tar.gz, and dl/version (deploy-from-mochi.sh)
#   publish-clients.sh --add PLAT V    a client for PLAT (darwin-arm64, ...) of protocol V, read from
#                                      stdin (tools/site/mochid/deploy.sh, from the MBP)
#
# A new build drops the other platforms' clients (built from an older build), so `mochi upgrade`
# there builds from the published source until deploy.sh adds them again.
#
# Layout under $WWW/dl: version (the deployed protocol), vN/mochi-PLAT, vN/mochi-PLAT.sha256,
# vN/src.tar.gz, vN/src.tar.gz.sha256, vN/head (the build: the change the clients were built
# from, as `mochi version --build` says; written before dl/version). Every file is
# written beside its name and renamed, so a client never fetches half of one.
set -e
WWW=${WWW:-/var/www/mochi}
put() { # put FILE NAME: FILE as $D/NAME with its .sha256, both by rename
  chmod 644 "$1"; [ "${2#mochi-}" = "$2" ] || chmod 755 "$1"
  (cd "$(dirname "$1")" && sha256sum "$(basename "$1")" | sed "s/ .*/  $2/") > "$D/$2.sha256.tmp"
  mv -f "$1" "$D/$2"; chmod 644 "$D/$2.sha256.tmp"; mv -f "$D/$2.sha256.tmp" "$D/$2.sha256"
}
if [ "$1" = --add ]; then
  plat=$2; v=$3
  case "$plat" in *[!a-z0-9_-]*|'') echo "publish-clients: bad platform '$plat'" >&2; exit 2;; esac
  case "$v" in *[!0-9]*|'') echo "publish-clients: bad version '$v'" >&2; exit 2;; esac
  D=$WWW/dl/v$v; install -d -m 755 "$WWW/dl" "$D"
  cat > "$D/mochi-$plat.tmp"
  [ -s "$D/mochi-$plat.tmp" ] || { rm -f "$D/mochi-$plat.tmp"; echo "publish-clients: empty client" >&2; exit 1; }
  put "$D/mochi-$plat.tmp" "mochi-$plat"
  echo "published $plat client: dl/v$v/mochi-$plat"
  exit 0
fi
SRC=${1:-/srv/mochid-src}; BIN=$SRC/spec/.lake/build/bin/mochi
# The stable human bootstrap discovers the deployed protocol through dl/version.
mkdir -p "$WWW/dl"
cp "$SRC/tools/site/mochid/install-client.sh" "$WWW/dl/install.sh.tmp"
chmod 644 "$WWW/dl/install.sh.tmp"
mv -f "$WWW/dl/install.sh.tmp" "$WWW/dl/install.sh"
v=$("$BIN" version | sed -n 's/^mochi protocol \([0-9]*\)$/\1/p')
[ -n "$v" ] || { echo "publish-clients: $BIN does not say its protocol (mochi version)" >&2; exit 1; }
D=$WWW/dl/v$v; install -d -m 755 "$WWW/dl" "$D"
cp "$BIN" "$D/mochi-linux-$(uname -m).tmp" && put "$D/mochi-linux-$(uname -m).tmp" "mochi-linux-$(uname -m)"
tar czf "$D/src.tar.gz.tmp" --exclude=.lake --exclude=.mochi --exclude=__pycache__ -C "$SRC/" .
put "$D/src.tar.gz.tmp" src.tar.gz
# clients of other platforms were built from an older build: drop them before the new head
# is written, so `mochi upgrade` there builds from this source (its check would refuse an
# older binary) until deploy.sh adds that platform's client again
for f in "$D"/mochi-*; do
  case "$f" in *.sha256|*.tmp|"$D/mochi-linux-$(uname -m)") continue;; esac
  [ -f "$f" ] || continue
  rm -f "$f.sha256" "$f"; echo "publish-clients: dropped $(basename "$f") (an older build; deploy.sh adds it again)"
done
# the build the client says it is (deploy-from-mochi.sh stamps it; `mochi upgrade` fetches a newer one)
b=$("$BIN" version --build 2>/dev/null | sed -n 's/^\([0-9][0-9]*\)$/\1/p')
[ -n "$b" ] || b=$(cat "$SRC/.mochi/base" 2>/dev/null || true)
[ -z "$b" ] || { echo "$b" > "$D/head.tmp"; chmod 644 "$D/head.tmp"; mv -f "$D/head.tmp" "$D/head"; }
echo "$v" > "$WWW/dl/version.tmp"; chmod 644 "$WWW/dl/version.tmp"; mv -f "$WWW/dl/version.tmp" "$WWW/dl/version"
echo "published protocol $v build ${b:-?}: dl/v$v/mochi-linux-$(uname -m), dl/v$v/src.tar.gz; dl/version = $v"
