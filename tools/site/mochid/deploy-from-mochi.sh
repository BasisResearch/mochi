#!/bin/sh
# Deploy the box from the canonical Mochi store (C23: Mochi develops in Mochi).
# Run as root on the box. Clones over the public read endpoint and checks out
# one numbered revision: the sole head, or the newest box-green numbered
# snapshot when main has several heads. Never creates or deploys a merged view.
# Builds mochi, mochid and mogi there, points /srv/mochid-src
# at that checkout and runs install.sh, then restarts whichever mochid mode is
# enabled, publishes the linux client and the source for `mochi upgrade`
# (publish-clients.sh), and last installs the statement check (install-statements.sh) and the
# nightly Lean-version check (install-lean-versions.sh) and the build-cache fill
# (install-build-cache.sh), none of which stops a deploy.
# If the wire protocol's version changed, it says so. From the MBP, run deploy.sh instead:
# it runs this, then adds the macOS client. Undo: the previous binaries are kept in /root/bin-prev.
set -e
DEPLOY_TOOLS=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
export HOME=/root PATH=/root/.elan/bin:$PATH
B=/srv/mochi-build; M=/srv/mochid/bin/mochi; URL=http://127.0.0.1:7878
# Install this script and its matching helper together, including when this
# script is copied to /root. Fail before cloning rather than run an older
# helper whose implicit head checkout could publish a merge.
if [ "$(python3 "$DEPLOY_TOOLS/head-view.py" --version 2>/dev/null)" != "mochi deploy numbered selector 3" ]; then
  echo "deploy: install the matching tools/site/mochid/head-view.py beside this script; nothing deployed" >&2
  exit 1
fi
n=deploy-$(date +%s)
rm -rf $B.new && mkdir -p $B.new && cd $B.new
$M clone $URL store >/dev/null
set --
if [ -n "${MOCHI_DEPLOY_REVISION:-}" ]; then
  set -- --revision "$MOCHI_DEPLOY_REVISION"
fi
# MOCHI_DEPLOY_FORCE=1 deploys a revision with no passing regression-suite verdict. It
# is an operator decision and head-view.py says so on stderr, so the journal shows a
# forced deploy rather than a gated one.
if [ -n "${MOCHI_DEPLOY_FORCE:-}" ]; then
  set -- "$@" --force
fi
build=$(cd store && python3 "$DEPLOY_TOOLS/head-view.py" "$M" "$n" \
  --statements "${MOCHI_DEPLOY_STATEMENTS_FILE:-${MOCHI_WWW:-/var/www/mochi}/statements/mochi.json}" \
  --suite "${MOCHI_DEPLOY_SUITE_FILE:-${MOCHI_WWW:-/var/www/mochi}/statements/mochi-suite.json}" "$@")
mv store/ws/$n ws-$n && mkdir -p ws && mv ws-$n ws/$n
[ -d $B/src/spec/.lake ] && cp -a $B/src/spec/.lake ws/$n/spec/
# stamp the selected real revision into the clients (Mochi/BuildInfo.lean), so `mochi upgrade`
# fetches a newer build of the same protocol; publish-clients.sh publishes it as dl/vN/head
sed -i "s/^def buildChange : Nat := .*/def buildChange : Nat := $build/" ws/$n/spec/Mochi/BuildInfo.lean
# Preserve Lake's exit status; a tail pipeline could accept stale seed binaries.
if ! (cd ws/$n/spec && LEAN_NUM_THREADS=${MOCHI_LEAN_THREADS:-6} nice lake build mochi mochid mogi) >"$B.new/build.log" 2>&1; then
  tail -40 "$B.new/build.log" >&2
  echo "deploy: build of revision $build failed; installed binaries unchanged" >&2
  exit 1
fi
tail -1 "$B.new/build.log"
if [ "$(ws/$n/spec/.lake/build/bin/mochi version --build)" != "$build" ]; then
  echo "deploy: built client does not identify revision $build; installed binaries unchanged" >&2
  exit 1
fi
wire() { sed -n 's/^def version : UInt8 := \([0-9]*\).*/\1/p' "$1/spec/Mochi/Remote/Wire.lean" 2>/dev/null; }
vold=$(wire /srv/mochid-src); vnew=$(wire ws/$n)
mkdir -p /root/bin-prev && cp -p /srv/mochid/bin/* /root/bin-prev/
rm -rf $B.old; [ -e $B ] && mv $B $B.old
mkdir -p $B && mv ws/$n $B/src
cd / && rm -rf $B.new $B.old
# /srv/mochid-src was a git checkout before C23; keep it aside once, then it is a link
[ -L /srv/mochid-src ] || { rm -rf /srv/mochid-src.git; mv /srv/mochid-src /srv/mochid-src.git; }
ln -sfn $B/src /srv/mochid-src
[ -L /srv/mochi-site-src ] || rm -rf /srv/mochi-site-src
ln -sfn /srv/mochid-src /srv/mochi-site-src
MOCHI_STATEMENTS_LATER=1 sh /srv/mochid-src/tools/site/mochid/install.sh
if systemctl is-enabled -q mochid.service 2>/dev/null; then systemctl restart mochid.service; else systemctl restart mochid.socket; fi
# every other project's daemon (docs/mochid.md, "Projects")
/srv/mochid/bin/mochid projects list /etc/mochid/projects | while read -r p _; do
  [ "$p" = mochi ] || systemctl restart mochid-project@$p.service
done
# the clients of this protocol, for `mochi upgrade` (linux here; deploy.sh adds macOS from the MBP)
sh /srv/mochid-src/tools/site/mochid/publish-clients.sh /srv/mochid-src
# last, so it never stops a deploy: the check of spec/'s pinned statements (builds leanfacts once)
sh /srv/mochid-src/tools/site/mochid/install-statements.sh || echo "*** the statement check did not install: run install-statements.sh"
# The per-head regression suite, installed on the same terms: last, and never fatal.
sh /srv/mochid-src/tools/site/mochid/install-suite.sh || echo "*** the suite check did not install: run install-suite.sh"
# The restart above kills whatever check was running, and the checker records that as
# FAILED exit 5 -- it cannot tell a deploy from a broken daemon. Start a fresh run under
# the new code so the head gets a real verdict without waiting for the next landing to
# fire the .path unit (C31-R-statements-restart: the 2028 deploy left "2028 FAILED exit
# 5: mochi workspace failed" and it had to be restarted by hand). Never stops a deploy.
systemctl start mochi-statements@mochi.service 2>/dev/null \
  || echo "*** could not start mochi-statements@mochi.service: start it by hand"
# And the suite, so this head gets a verdict without waiting for the next landing to fire
# the .path unit -- otherwise the revision just deployed is the one that cannot be
# redeployed, because it has no suite verdict of its own. --no-block: the suite is tens of
# minutes and must not hold the deploy open.
systemctl start --no-block mochi-suite@mochi.service 2>/dev/null \
  || echo "*** could not start mochi-suite@mochi.service: start it by hand"
# and the nightly Lean-version check (C29-D1), also never stopping a deploy
sh /srv/mochid-src/tools/site/mochid/install-lean-versions.sh || echo "*** the nightly Lean-version check did not install: run install-lean-versions.sh"
# and the build-cache fill after landings (C15a-D1), also never stopping a deploy
sh /srv/mochid-src/tools/site/mochid/install-build-cache.sh || echo "*** the build-cache fill did not install: run install-build-cache.sh"
# REFRESH THE OPERATOR'S OWN COPY OF THESE TOOLS FROM THE TREE JUST DEPLOYED.
#
# The box deploys with /root/deploy-tools/deploy-from-mochi.sh, not the tree's copy, and
# nothing kept the two in step: on 2026-12-24 the box's pair was still Dec 17's, so the
# regression-suite gate added to the tree (C31-R-suite-per-head) had no effect on the 2066
# deploy at all -- no --suite, no install-suite, no mochi-suite unit. The version check at
# the top of this script does NOT catch that: it compares this script with the helper
# BESIDE IT, so a stale pair agrees with itself and passes.
#
# Replaced by install+mv, which swaps the directory entry rather than rewriting the file,
# so the shell executing this very script keeps reading the bytes it opened. The new copy
# therefore takes effect on the NEXT deploy, which is also why this says plainly what it
# changed: a gate added to the tree is one deploy behind until that happens.
refresh_tools() {
  rt_src=$1; rt_dst=$DEPLOY_TOOLS; rt_said=0
  [ -d "$rt_dst" ] || return 0
  for rt_f in deploy-from-mochi.sh head-view.py; do
    [ -f "$rt_src/$rt_f" ] || continue
    if ! cmp -s "$rt_src/$rt_f" "$rt_dst/$rt_f"; then
      install -m 755 "$rt_src/$rt_f" "$rt_dst/$rt_f.new" && mv "$rt_dst/$rt_f.new" "$rt_dst/$rt_f" || {
        echo "*** could not refresh $rt_dst/$rt_f from the deployed tree; do it by hand" >&2; continue; }
      cmp -s "$rt_src/$rt_f" "$rt_dst/$rt_f" || {
        echo "*** $rt_dst/$rt_f is not the file in the tree after copying it" >&2; continue; }
      echo "*** refreshed $rt_dst/$rt_f from the deployed tree (it was stale)"
      rt_said=1
    fi
  done
  [ "$rt_said" = 1 ] && echo "*** the refreshed deploy tools take effect on the NEXT deploy, not this one"
  return 0
}
# $B.new is gone by here (line 62): the checkout was moved to $B/src, which is what
# /srv/mochid-src links to and what install-statements.sh and install-suite.sh read.
refresh_tools "$B/src/tools/site/mochid"
echo "deployed Mochi revision $build (numbered checkout $n; no merge published)"
if [ "$vold" != "$vnew" ]; then
  echo "*** THE WIRE PROTOCOL CHANGED (version ${vold:-?} -> ${vnew:-?}): old clients are refused with"
  echo "*** \"upgrade your mochi client\" and the command: mochi upgrade (agents with MOCHI_AUTO_UPGRADE=1"
  echo "*** upgrade themselves). Run from the MBP, deploy.sh also publishes the macOS client."
fi
