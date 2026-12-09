#!/bin/sh
# Deploy the box from the canonical Mochi store (C23: Mochi develops in Mochi).
# Run as root on the box. Checks out Mochi's head read-only (a clone over the
# public /api/v1/read endpoint, then a workspace in that throwaway clone: if main
# has several heads, the merge-heads change is made in the clone, never on the
# canonical store), builds mochi, mochid and mogi there, points /srv/mochid-src
# at that checkout and runs install.sh, then restarts whichever mochid mode is
# enabled, publishes the linux client and the source for `mochi upgrade`
# (publish-clients.sh), and last installs the statement check (install-statements.sh) and the
# nightly Lean-version check (install-lean-versions.sh) and the build-cache fill
# (install-build-cache.sh), none of which stops a deploy.
# If the wire protocol's version changed, it says so. From the MBP, run deploy.sh instead:
# it runs this, then adds the macOS client. Undo: the previous binaries are kept in /root/bin-prev.
set -e
export HOME=/root PATH=/root/.elan/bin:$PATH
B=/srv/mochi-build; M=/srv/mochid/bin/mochi; URL=http://127.0.0.1:7878
n=deploy-$(date +%s)
rm -rf $B.new && mkdir -p $B.new && cd $B.new
$M clone $URL store >/dev/null
(cd store && $M workspace new $n --base head)
mv store/ws/$n ws-$n && mkdir -p ws && mv ws-$n ws/$n
[ -d $B/src/spec/.lake ] && cp -a $B/src/spec/.lake ws/$n/spec/
# stamp the change this checkout is into the clients (Mochi/BuildInfo.lean), so `mochi upgrade`
# fetches a newer build of the same protocol; publish-clients.sh publishes it as dl/vN/head
build=$(cat ws/$n/.mochi/base)
sed -i "s/^def buildChange : Nat := .*/def buildChange : Nat := $build/" ws/$n/spec/Mochi/BuildInfo.lean
(cd ws/$n/spec && lake build mochi mochid mogi 2>&1 | tail -1)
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
# and the nightly Lean-version check (C29-D1), also never stopping a deploy
sh /srv/mochid-src/tools/site/mochid/install-lean-versions.sh || echo "*** the nightly Lean-version check did not install: run install-lean-versions.sh"
# and the build-cache fill after landings (C15a-D1), also never stopping a deploy
sh /srv/mochid-src/tools/site/mochid/install-build-cache.sh || echo "*** the build-cache fill did not install: run install-build-cache.sh"
echo "deployed Mochi head (checkout $n, read-only; clients are build $build)"
if [ "$vold" != "$vnew" ]; then
  echo "*** THE WIRE PROTOCOL CHANGED (version ${vold:-?} -> ${vnew:-?}): old clients are refused with"
  echo "*** \"upgrade your mochi client\" and the command: mochi upgrade (agents with MOCHI_AUTO_UPGRADE=1"
  echo "*** upgrade themselves). Run from the MBP, deploy.sh also publishes the macOS client."
fi
