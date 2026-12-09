#!/bin/sh
# Install and enable the build-cache fill after landings on Mochi's own store (C15a, the lead's
# decision C15a-D1), and nothing else: mochi-build-cache-fill, the units
# mochi-build-cache@.path/.service with mochi-build-cache@mochi.path enabled, /var/lib/mochi/
# build-cache-fill, and the served cache directory owned by mochi (the fill runs as mochi). It
# builds with the pinned Lean in /opt/mochi-lean, which install-lean-versions.sh provides. It
# never restarts or reconfigures mochid. Idempotent. Run as root on the box from a checkout (SRC,
# default /srv/mochid-src); deploy-from-mochi.sh runs it after install-lean-versions.sh, and a
# failure here never stops a deploy.
set -e
SRC=${SRC:-/srv/mochid-src}; D=$SRC/tools/site/mochid; BIN=/srv/mochid/bin
CACHE=${MOCHI_BUILD_CACHE:-/var/www/mochi/build-cache}
id mochi >/dev/null 2>&1 || { echo "install-build-cache.sh: no user mochi (run install.sh first)" >&2; exit 1; }
install -d $BIN
install -m 755 $D/mochi-build-cache-fill $BIN/mochi-build-cache-fill.new && mv $BIN/mochi-build-cache-fill.new $BIN/mochi-build-cache-fill
install -d -o mochi -g mochi /var/lib/mochi/build-cache-fill
install -d -o mochi -g mochi "$CACHE"
chown -R mochi:mochi "$CACHE"
for u in mochi-build-cache@.path mochi-build-cache@.service; do install -m 644 $D/$u /etc/systemd/system/; done
systemctl daemon-reload
systemctl enable --now mochi-build-cache@mochi.path
echo "build-cache fill installed: mochi-build-cache@mochi.path $(systemctl is-active mochi-build-cache@mochi.path), cache $CACHE"
