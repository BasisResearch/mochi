#!/bin/sh
# Install from the checked source revision, then enable its separate timer.
# Requires install-statements.sh's toolchain, leanfacts and existing green history.
# Never restarts/reconfigures the production daemon or chooses a new baseline.
set -eu
SRC=${SRC:-/srv/mochid-src}
BIN=${MOCHI_BIN_DIR:-/srv/mochid/bin}
D=$SRC/tools/site/mochid
WORK=${MOCHI_MERGE_WORK:-/var/lib/mochi/checked-merge}
[ -x "$BIN/leanfacts" ] || { echo 'install-auto-merge: install-statements.sh must succeed first' >&2; exit 1; }
id mochi >/dev/null 2>&1 || { echo 'install-auto-merge: no mochi user' >&2; exit 1; }
install -d "$BIN"
for name in checked_merge.py checked_refresh.py; do
  install -m 755 "$SRC/tools/$name" "$BIN/$name.new"
  mv "$BIN/$name.new" "$BIN/$name"
  cmp -s "$SRC/tools/$name" "$BIN/$name"
done
for name in auto_checked_merge.py mochi-auto-merge; do
  install -m 755 "$D/$name" "$BIN/$name.new"
  mv "$BIN/$name.new" "$BIN/$name"
  cmp -s "$D/$name" "$BIN/$name"
done
install -d -m 700 -o mochi -g mochi "$WORK"
for unit in mochi-auto-merge.service mochi-auto-merge.timer; do
  install -m 644 "$D/$unit" "/etc/systemd/system/$unit"
  cmp -s "$D/$unit" "/etc/systemd/system/$unit"
done
systemctl daemon-reload
systemctl enable --now mochi-auto-merge.timer
echo 'auto-checked-merge installed: each numbered head green, full joined check and regressions, exact frontier, no override'
