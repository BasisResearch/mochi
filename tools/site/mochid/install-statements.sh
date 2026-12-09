#!/bin/sh
# Install and enable the check of spec/'s pinned statements on Mochi's own store (Kiran's rule,
# C27; docs/mochid.md, "Pinned statements of spec/"), and nothing else: leanfacts,
# mochi-statement-check, the units mochi-statements@.path/.service with mochi-statements@mochi.path
# enabled, /var/lib/mochi/statements and the toolchain copy in /opt/mochi-lean. It never restarts
# or reconfigures mochid. Idempotent. Run as root on the box from a checkout (SRC, default
# /srv/mochid-src); deploy-from-mochi.sh runs it last, and a failure here never stops a deploy.
# leanfacts is built here if the checkout has none, so the deploy's own build stays mochi, mochid
# and mogi (change 140's deploy stopped in install.sh on a missing leanfacts).
set -e
export HOME=/root PATH=/root/.elan/bin:$PATH
SRC=${SRC:-/srv/mochid-src}; D=$SRC/tools/site/mochid; BIN=/srv/mochid/bin
LF=$SRC/spec/.lake/build/bin/leanfacts
[ -x $LF ] || (cd $SRC/spec && lake build leanfacts 2>&1 | tail -1)
[ -x $LF ] || { echo "install-statements.sh: leanfacts did not build" >&2; exit 1; }
id mochi >/dev/null 2>&1 || { echo "install-statements.sh: no user mochi (run install.sh first)" >&2; exit 1; }
install -d $BIN
install -m 755 $LF $BIN/leanfacts.new && mv $BIN/leanfacts.new $BIN/leanfacts
install -m 755 $D/mochi-statement-check $BIN/mochi-statement-check.new && mv $BIN/mochi-statement-check.new $BIN/mochi-statement-check
# the toolchain spec/ builds with, readable by mochi (the check builds spec/ as mochi)
tc=$(sed 's#/#--#; s#:#---#' $SRC/spec/lean-toolchain)
if [ ! -d /opt/mochi-lean/$tc ]; then
  [ -d /root/.elan/toolchains/$tc ] || elan toolchain install "$(cat $SRC/spec/lean-toolchain)"
  install -d /opt/mochi-lean
  rm -rf /opt/mochi-lean/$tc.new && cp -a /root/.elan/toolchains/$tc /opt/mochi-lean/$tc.new && mv /opt/mochi-lean/$tc.new /opt/mochi-lean/$tc
fi
install -d -o mochi -g mochi /var/lib/mochi/statements
for u in mochi-statements@.path mochi-statements@.service; do install -m 644 $D/$u /etc/systemd/system/; done
systemctl daemon-reload
systemctl enable --now mochi-statements@mochi.path
echo "statement check installed: leanfacts, mochi-statement-check, toolchain $tc, mochi-statements@mochi.path $(systemctl is-active mochi-statements@mochi.path)"
