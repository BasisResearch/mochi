#!/bin/sh
# Install the SUITE gate on vibux as a USER unit (systemctl --user), from this checkout.
# Idempotent. It starts nothing and reconfigures no daemon.
#
# The STATEMENT gate is NOT here: the lead's mochi-host-statements@mochi.service already
# runs it on vibux, with its own state copied from the box, and two checkers writing
# www/statements/mochi.json would race. One gate, one writer.
#
# WHY THIS EXISTS. On the Hetzner box the gates were system units with User=mochi, and
# `install-suite.sh` was never run there at all -- which is why no revision had a passing
# suite verdict for a week and the box sat on a build from 2026-12-18 while main reached
# 2134 (board SPEED-suite-gate-never-passed). vibux runs Mochi as user services from
# ~/mochi-host, so the units differ; the CHECKERS are the same scripts, taking their
# paths from the environment, as they already did.
#
# What a deploy then needs from them: `head-view.py` refuses a revision with no passing
# statement verdict and no passing suite verdict. Producing the verdicts is this script's
# job; consulting them is the deploy's.
set -eu
SRC=${SRC:-$(CDPATH= cd -- "$(dirname -- "$0")/../../.." && pwd)}
D=$SRC/tools/site/mochid
HOST=${MOCHI_HOST_DIR:-$HOME/mochi-host}
UNITS=${XDG_CONFIG_HOME:-$HOME/.config}/systemd/user

[ -d "$HOST/bin" ] || { echo "install-host-gates.sh: no $HOST/bin; is Mochi installed here?" >&2; exit 1; }
[ -x "$HOST/bin/mochid" ] || { echo "install-host-gates.sh: no $HOST/bin/mochid" >&2; exit 1; }

# The suite runner, from this checkout. NOT mochi-project-env: the host's copy carries
# hand edits that are in no checkout -- the registry default and a /srv -> $HOME rewrite
# -- and installing this tree's over it breaks every script that sources it. I did exactly
# that on 2026-12-25 and had to put the edits back by hand. If the tree should carry them,
# land them; until then, leave that file alone.
install -m 644 "$D/../../checked_history.py" "$HOST/bin/checked_history.py.new"
mv "$HOST/bin/checked_history.py.new" "$HOST/bin/checked_history.py"
cmp "$D/../../checked_history.py" "$HOST/bin/checked_history.py"
install -m 755 "$D/mochi-suite-check" "$HOST/bin/mochi-suite-check.new"
mv "$HOST/bin/mochi-suite-check.new" "$HOST/bin/mochi-suite-check"
cmp -s "$D/mochi-suite-check" "$HOST/bin/mochi-suite-check" || {
  echo "install-host-gates.sh: $HOST/bin/mochi-suite-check is not the script in $D" >&2; exit 1; }

install -d "$HOST/state/suite" "$HOST/www/mochi/statements"
install -d "$UNITS"
for u in mochi-host-suite.service mochi-host-suite.path; do
  install -m 644 "$D/$u" "$UNITS/$u"
done
systemctl --user daemon-reload
systemctl --user enable --now mochi-host-suite.path
echo "host gates installed from change $(cat "$SRC/.mochi/base" 2>/dev/null || echo unknown):"
echo "  suite: $(systemctl --user is-active mochi-host-suite.path)"
echo "  verdict: $HOST/www/mochi/statements/mochi-suite.json"
echo "  statements are the lead's mochi-host-statements@mochi.service, not this script's"
