#!/bin/sh
# Install and enable the per-head regression suite on Mochi's own store: the runner
# mochi-suite-check, the units mochi-suite@.path/.service with mochi-suite@mochi.path
# enabled, and /var/lib/mochi/suite. It never restarts or reconfigures mochid, and it
# builds nothing -- the suite builds its own checkout. Idempotent. Run as root on the box
# from a checkout (SRC, default /srv/mochid-src).
#
# WHY THIS EXISTS: the suite ran only inside the auto-merge's JOIN, and a single head
# skips the join ("no join needed"), so a single-head revision was deployed with only the
# statement check behind it. The statement check answers a different question and cannot
# stand in for the suite.
set -e
SRC=${SRC:-/srv/mochid-src}; D=$SRC/tools/site/mochid; BIN=${MOCHI_BIN_DIR:-/srv/mochid/bin}
id mochi >/dev/null 2>&1 || { echo "install-suite.sh: no user mochi (run install.sh first)" >&2; exit 1; }
install -d $BIN
install -m 755 $D/mochi-suite-check $BIN/mochi-suite-check.new && mv $BIN/mochi-suite-check.new $BIN/mochi-suite-check
# The same comparison install-statements.sh makes, for the same reason: a deploy that
# installs something older than its own checkout is silent unless something looks.
cmp -s $D/mochi-suite-check $BIN/mochi-suite-check || {
  echo "install-suite.sh: $BIN/mochi-suite-check is not the script in $D" >&2; exit 1; }
install -d -o mochi -g mochi /var/lib/mochi/suite
for u in mochi-suite@.path mochi-suite@.service; do install -m 644 $D/$u /etc/systemd/system/; done
systemctl daemon-reload
systemctl enable --now mochi-suite@mochi.path
echo "suite check installed: mochi-suite-check from change $(cat $SRC/.mochi/base 2>/dev/null || echo unknown), mochi-suite@mochi.path $(systemctl is-active mochi-suite@mochi.path)"
