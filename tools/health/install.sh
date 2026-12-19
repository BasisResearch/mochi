#!/bin/sh
# Install the Mochi health view on the box. Private by construction: everything it
# writes lives under /srv/mochi-health (0700) and /var/lib/mochi-health (0700), and
# NEITHER is under /var/www/mochi, so Caddy never serves it. Read it over ssh, or
# put it behind an authenticated vhost of its own.
# Usage: tools/health/install.sh   (as root, on the box)
set -eu
D=$(cd "$(dirname "$0")" && pwd)
install -d -m 0700 /srv/mochi-health /srv/mochi-health/bin /srv/mochi-health/drop-in
install -d -m 0700 /var/lib/mochi-health
for f in journal.py registry.py store.py render.py mochi_health.py collect_reports.py; do
  install -m 0700 "$D/$f" /srv/mochi-health/bin/"$f"
done
install -m 0644 "$D/mochi-health.service" /etc/systemd/system/mochi-health.service
install -m 0644 "$D/mochi-health.timer"   /etc/systemd/system/mochi-health.timer
systemctl daemon-reload
systemctl enable --now mochi-health.timer
echo "installed; the first run is within 3 minutes, then every 15."
echo "read it with:  cat /srv/mochi-health/summary.txt"
echo "the page is /srv/mochi-health/health.html -- private; do not copy it under /var/www."
