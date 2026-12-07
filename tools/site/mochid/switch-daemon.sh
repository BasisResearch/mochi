#!/bin/sh
# Switch the box from one mochid process per connection to the daemon (run as
# root from /srv/mochid-src after `lake build mochi mochid mogi` and install.sh).
# Undo: systemctl disable --now mochid.service; systemctl enable --now mochid.socket
set -e
D=/srv/mochid-src/tools/site/mochid
install -d -m 750 -g mochi /etc/mochid
install -m 640 -g mochi /etc/caddy/mochi-token /etc/mochid/token
install -m 644 $D/mochid.service /etc/systemd/system/
systemctl daemon-reload
systemctl disable --now mochid.socket
systemctl enable --now mochid.service
sleep 2
curl -sf http://127.0.0.1:7878/api >/dev/null && echo "mochid daemon: up"
