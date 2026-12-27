#!/bin/sh
# A published Linux client must start on a Linux that is not the one that built it: the
# 2157 publish shipped one whose ELF interpreter was in /nix/store, and aws-dev could not
# run it. Also pins that a dropped platform is reported as an incomplete release.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)
exec python3 -B "$R/tools/site/mochid/publish_clients_test.py" \
  --script "$R/tools/site/mochid/publish-clients.sh"
