#!/bin/sh
# Install mochid on the box (run as root from /srv/mochid-src after `lake build mochi mochid mogi`).
# Idempotent. Seeds /srv/mochi from SEED (a directory holding .mochi) if there is no store yet.
set -e
SRC=/srv/mochid-src; D=$SRC/tools/site/mochid; SEED=${SEED:-/srv/mochi-dogfood}
id mochi >/dev/null 2>&1 || useradd --system --create-home --home-dir /var/lib/mochi --shell /usr/sbin/nologin mochi
install -d /srv/mochid/bin
for b in mochi mochid mogi; do install -m 755 $SRC/spec/.lake/build/bin/$b /srv/mochid/bin/$b.new; mv /srv/mochid/bin/$b.new /srv/mochid/bin/$b; done
install -m 755 $D/mochi-after-land /srv/mochid/bin/mochi-after-land
install -m 755 $D/mochi-github-sync /srv/mochid/bin/mochi-github-sync
if [ ! -d /srv/mochi/.mochi ]; then
  install -d -o mochi -g mochi /srv/mochi
  cp -a $SEED/.mochi /srv/mochi/.mochi
fi
chown -R mochi:mochi /srv/mochi
if [ ! -d /srv/mochi-mirror ]; then
  git clone -q https://github.com/BasisResearch/mochi /srv/mochi-mirror
  git -C /srv/mochi-mirror remote set-url --push origin git@github.com:BasisResearch/mochi.git
fi
chown -R mochi:mochi /srv/mochi-mirror
install -d -o mochi -g mochi -m 700 /var/lib/mochi/.ssh
[ -f /var/lib/mochi/.ssh/id_ed25519 ] || runuser -u mochi -- ssh-keygen -q -t ed25519 -N '' -C 'mochid mirror' -f /var/lib/mochi/.ssh/id_ed25519
runuser -u mochi -- sh -c 'ssh-keygen -F github.com -f /var/lib/mochi/.ssh/known_hosts >/dev/null || ssh-keyscan -t ed25519 github.com >> /var/lib/mochi/.ssh/known_hosts 2>/dev/null'
chgrp mochi /var/www/mochi; chmod g+w /var/www/mochi
[ ! -f /var/www/mochi/forge.html ] || chgrp mochi /var/www/mochi/forge.html
for u in mochid.socket mochid@.service mochi-mirror.path mochi-mirror.service mochi-github-sync.service mochi-github-sync.timer; do install -m 644 "$D/$u" /etc/systemd/system/; done
systemctl daemon-reload
# the daemon (switch-daemon.sh) and the per-connection socket both listen on 7878: keep whichever is enabled
if systemctl is-enabled -q mochid.service 2>/dev/null; then systemctl enable --now mochi-mirror.path mochi-github-sync.timer
else systemctl enable --now mochid.socket mochi-mirror.path mochi-github-sync.timer; fi
# the forge page now comes from the canonical store, not from an import of GitHub's main
systemctl disable --now mochi-forge.timer 2>/dev/null || true
