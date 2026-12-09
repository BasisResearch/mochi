#!/bin/sh
# Install and enable the nightly Lean-version check of Mochi's spec (C29, the lead's decision
# C29-D1), and nothing else: mochi-lean-versions, the units mochi-lean-versions@.service/.timer
# with mochi-lean-versions@mochi.timer enabled, /var/lib/mochi/lean-versions, the list of
# toolchains /etc/mochid/lean-versions (written once; edit it by hand to follow a new release
# candidate) and a copy of each listed toolchain and of the pin in /opt/mochi-lean, readable by
# mochi (C29-D2: the checks use their own copies, not root's elan). It never restarts or
# reconfigures mochid. Idempotent. Run as root on the box from a checkout (SRC, default
# /srv/mochid-src); deploy-from-mochi.sh runs it after install-statements.sh, and a failure here
# never stops a deploy.
set -e
export HOME=/root PATH=/root/.elan/bin:$PATH
SRC=${SRC:-/srv/mochid-src}; D=$SRC/tools/site/mochid; BIN=/srv/mochid/bin
CONF=/etc/mochid/lean-versions
id mochi >/dev/null 2>&1 || { echo "install-lean-versions.sh: no user mochi (run install.sh first)" >&2; exit 1; }
pin=$(cat $SRC/spec/lean-toolchain)
dir() { printf %s "$1" | sed 's#/#--#; s#:#---#'; }
install -d $BIN
install -m 755 $D/mochi-lean-versions $BIN/mochi-lean-versions.new && mv $BIN/mochi-lean-versions.new $BIN/mochi-lean-versions
# first install only: the newest leanprover/lean4 toolchain elan has, if it sorts after the pin
if [ ! -f $CONF ]; then
  newest=$( { ls /root/.elan/toolchains 2>/dev/null | sed -n 's#^leanprover--lean4---#leanprover/lean4:#p'; echo "$pin"; } | sort -V | tail -1)
  { echo "# Toolchains the nightly check (mochi-lean-versions) builds Mochi's spec with, besides"
    echo "# spec/lean-toolchain; one per line. Rerun install-lean-versions.sh after editing."
    [ "$newest" = "$pin" ] || echo "$newest"; } > $CONF.new
  chmod 644 $CONF.new && mv $CONF.new $CONF
fi
# the pin and each listed toolchain in /opt/mochi-lean (copied from root's elan, fetched once if missing)
for tc in $pin $(grep -v '^[[:space:]]*#' $CONF); do
  d=$(dir "$tc")
  [ -d /opt/mochi-lean/$d ] && continue
  [ -d /root/.elan/toolchains/$d ] || elan toolchain install "$tc"
  install -d /opt/mochi-lean
  rm -rf /opt/mochi-lean/$d.new && cp -a /root/.elan/toolchains/$d /opt/mochi-lean/$d.new && mv /opt/mochi-lean/$d.new /opt/mochi-lean/$d
done
install -d -o mochi -g mochi /var/lib/mochi/lean-versions
for u in mochi-lean-versions@.service mochi-lean-versions@.timer; do install -m 644 $D/$u /etc/systemd/system/; done
systemctl daemon-reload
systemctl enable --now mochi-lean-versions@mochi.timer
echo "nightly Lean-version check installed: pin $pin, also: $(grep -v '^[[:space:]]*#' $CONF | tr '\n' ' ')mochi-lean-versions@mochi.timer $(systemctl is-active mochi-lean-versions@mochi.timer)"
