#!/bin/sh
# Install the box's fleet hygiene (board C31-R3), as root from a Mochi checkout. Idempotent.
#   fleet.slice           low CPU/IO weight and a memory cap for fleet jobs
#   /usr/local/bin/fleet-run    run a job in it at nice 10
#   /usr/local/bin/fleet-check  + fleet-check.timer: journal warning on overload or leaked processes
# The mochid units' CPUWeight/IOWeight=1000 come with tools/site/mochid/install.sh.
set -e
B=$(cd "$(dirname "$0")" && pwd)
install -m 755 "$B/fleet-run" /usr/local/bin/fleet-run
install -m 755 "$B/fleet-check" /usr/local/bin/fleet-check
for u in fleet.slice fleet-check.service fleet-check.timer; do install -m 644 "$B/$u" /etc/systemd/system/; done
systemctl daemon-reload
systemctl enable --now fleet-check.timer
echo "fleet hygiene installed: fleet-run, fleet.slice, fleet-check.timer"
