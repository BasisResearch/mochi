#!/bin/sh
# Run as root after installing the private health collector.
set -eu
cd "$(dirname "$0")"
test -f /srv/mochi-health/bin/journal.py
test -f /srv/mochi-health/bin/registry.py
test ! -L /var/www/mochi/telemetry
install -d -m 0755 /var/www/mochi/telemetry
install -d -m 755 /usr/local/lib/mochi-telemetry
install -m 644 cli_metrics.py /usr/local/lib/mochi-telemetry/
install -m 644 mochi-client-metrics.service /etc/systemd/system/
install -m 0600 cli_metrics.py telemetry.py telemetry.html /srv/mochi-health/bin/
cat > /etc/systemd/system/mochi-telemetry.service <<'UNIT'
[Unit]
Description=Public Mochi request statistics
[Service]
Type=oneshot
ExecStart=/usr/bin/python3 -B /srv/mochi-health/bin/telemetry.py
StateDirectory=mochi-telemetry
StateDirectoryMode=0700
ProtectSystem=strict
ReadWritePaths=/var/www/mochi/telemetry
ProtectHome=true
PrivateTmp=true
NoNewPrivileges=true
MemoryMax=256M
TimeoutStartSec=120
Nice=10
UNIT
cat > /etc/systemd/system/mochi-telemetry.timer <<'UNIT'
[Unit]
Description=Update public Mochi request statistics
[Timer]
OnCalendar=*:0/15
Persistent=true
[Install]
WantedBy=timers.target
UNIT
systemctl daemon-reload
systemctl enable mochi-client-metrics.service
systemctl restart mochi-client-metrics.service
systemctl start mochi-telemetry.service
systemctl enable --now mochi-telemetry.timer
