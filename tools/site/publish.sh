#!/bin/sh
# Publish mochi.kirancodes.me: render the project map here, copy it to the box.
# The experiment page is rebuilt on the box by mochi-site.timer from /root/e1runs.
set -e
: "${MOCHI_HOST:?set MOCHI_HOST to the site machine}"
cd "$(dirname "$0")/../.."
coord/render.sh >/dev/null
scp -q -o BatchMode=yes map/index.html root@$MOCHI_HOST:/var/www/mochi/fleet.html
scp -q -o BatchMode=yes tools/site/build_experiment.py root@$MOCHI_HOST:/usr/local/bin/mochi-build-experiment
echo published
