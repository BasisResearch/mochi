#!/bin/sh
# Install and enable the check of spec/'s pinned statements on Mochi's own store (Kiran's rule,
# C27; docs/mochid.md, "Pinned statements of spec/"), and nothing else: leanfacts,
# mochi-statement-check, the units mochi-statements@.path/.service with mochi-statements@mochi.path
# enabled, /var/lib/mochi/statements and the toolchain copy in /opt/mochi-lean. It never restarts
# or reconfigures mochid. Idempotent. Run as root on the box from a checkout (SRC, default
# /srv/mochid-src); deploy-from-mochi.sh runs it last, and a failure here never stops a deploy.
# leanfacts is built here, not in the deploy's own build, which stays mochi, mochid and mogi
# (change 140's deploy stopped in install.sh on a missing leanfacts). It is built on EVERY run
# and not only when the checkout has none: deploy-from-mochi.sh copies the previous deploy's
# .lake into the new checkout (`cp -a $B/src/spec/.lake`), which brings
# .lake/build/bin/leanfacts with it, so `[ -x $LF ]` was true on every deploy after the first
# and the stale binary was installed unchanged -- Lake was never asked, so it never noticed
# LeanFacts.lean had changed. That is why the statement check kept being OOM-killed with
# byte-identical figures (anon-rss 25 GB, total-vm 33 GB) across deploys that were supposed to
# carry the fix. Lake is incremental: an unchanged leanfacts costs nothing here.
set -e
export HOME=/root PATH=/root/.elan/bin:$PATH
SRC=${SRC:-/srv/mochid-src}; D=$SRC/tools/site/mochid; BIN=${MOCHI_BIN_DIR:-/srv/mochid/bin}
LF=$SRC/spec/.lake/build/bin/leanfacts
(cd $SRC/spec && lake build leanfacts 2>&1 | tail -1)
[ -x $LF ] || { echo "install-statements.sh: leanfacts did not build" >&2; exit 1; }
# Lake's own verdict that this binary is the one these sources build: --no-build
# exits non-zero if anything would be rebuilt. This is what makes installing a
# stale leanfacts impossible rather than merely unlikely -- the same idiom
# leanfacts uses on the tree it reads (Olean.freshBuild, LeanFacts.freshModules).
(cd $SRC/spec && lake build --no-build leanfacts) >/dev/null 2>&1 || {
  echo "install-statements.sh: leanfacts in $SRC/spec is not current for its sources" >&2
  echo "  (lake build --no-build leanfacts says it would rebuild; refusing to install it)" >&2
  exit 1; }
id mochi >/dev/null 2>&1 || { echo "install-statements.sh: no user mochi (run install.sh first)" >&2; exit 1; }
install -d $BIN
install -m 755 $LF $BIN/leanfacts.new && mv $BIN/leanfacts.new $BIN/leanfacts
cmp -s $LF $BIN/leanfacts || { echo "install-statements.sh: $BIN/leanfacts is not the binary just built" >&2; exit 1; }
install -m 644 "$SRC/tools/checked_history.py" "$BIN/checked_history.py.new" && mv "$BIN/checked_history.py.new" "$BIN/checked_history.py"
install -m 755 $D/mochi-statement-check $BIN/mochi-statement-check.new && mv $BIN/mochi-statement-check.new $BIN/mochi-statement-check
# Every file this installs is compared with what the deployed head holds, for the
# reason the leanfacts check above exists: a deploy that installs something older
# than its own checkout is the failure that cost two deploys and three OOM kills,
# and it is silent unless something looks.
cmp -s "$SRC/tools/checked_history.py" "$BIN/checked_history.py" || {
  echo "install-statements.sh: checked_history.py does not match source" >&2; exit 1; }
cmp -s $D/mochi-statement-check $BIN/mochi-statement-check || {
  echo "install-statements.sh: $BIN/mochi-statement-check is not the script in $D" >&2; exit 1; }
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
echo "statement check installed: leanfacts $(md5sum $BIN/leanfacts 2>/dev/null | cut -c1-12) built from change $(cat $SRC/.mochi/base 2>/dev/null || echo unknown), mochi-statement-check, toolchain $tc, mochi-statements@mochi.path $(systemctl is-active mochi-statements@mochi.path)"
