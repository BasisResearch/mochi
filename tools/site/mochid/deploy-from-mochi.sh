#!/bin/sh
# Deploy the box from the canonical Mochi store (C23: Mochi develops in Mochi).
# Run as root on the box. Checks out Mochi's head through the local mochid, builds
# mochi, mochid and mogi there, points /srv/mochid-src at that checkout and runs
# install.sh, then restarts whichever mochid mode is enabled. Undo: the previous
# binaries are kept in /root/bin-prev.
set -e
export HOME=/root PATH=/root/.elan/bin:$PATH
B=/srv/mochi-build; M=/srv/mochid/bin/mochi; URL=http://127.0.0.1:7878
export MOCHI_TOKEN=$(cat /etc/caddy/mochi-token)
n=deploy-$(date +%s)
rm -rf $B.new && mkdir -p $B.new && cd $B.new
$M workspace new $n --base head --remote $URL
[ -d $B/src/spec/.lake ] && cp -a $B/src/spec/.lake ws/$n/spec/
(cd ws/$n/spec && lake build mochi mochid mogi 2>&1 | tail -1)
mkdir -p /root/bin-prev && cp -p /srv/mochid/bin/* /root/bin-prev/
rm -rf $B.old; [ -e $B ] && mv $B $B.old
mkdir -p $B && mv ws/$n $B/src
cd / && rm -rf $B.new $B.old
$M workspace rm $n --remote $URL >/dev/null 2>&1 || true   # forget the workspace; the files now live in $B/src
# /srv/mochid-src was a git checkout before C23; keep it aside once, then it is a link
[ -L /srv/mochid-src ] || { rm -rf /srv/mochid-src.git; mv /srv/mochid-src /srv/mochid-src.git; }
ln -sfn $B/src /srv/mochid-src
[ -L /srv/mochi-site-src ] || rm -rf /srv/mochi-site-src
ln -sfn /srv/mochid-src /srv/mochi-site-src
sh /srv/mochid-src/tools/site/mochid/install.sh
if systemctl is-enabled -q mochid.service 2>/dev/null; then systemctl restart mochid.service; else systemctl restart mochid.socket; fi
echo "deployed Mochi head (workspace $n)"
