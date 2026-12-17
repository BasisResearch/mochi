#!/bin/sh
# C3 over modes counterexample. Main changes only other.txt; the workspace's own
# chmod -x and link-to-plain edits must survive a successful refresh.
# Permanent regression for the mode-loss counterexample landed in 1752.
set -u
B=$(cd "$(dirname "$0")/../../../spec" && pwd)/.lake/build/bin
M=${1:-$B/mochi}
[ -x "$M" ] || { echo 'FAIL: build mochi first'; exit 2; }
T=$(mktemp -d); trap 'rm -rf "$T"' 0
cd "$T" || exit 2
fail() { echo "FAIL: $*"; exit 2; }
mkdir -p src repo
printf 'echo hi\n' > src/run.sh
printf 'untouched target\n' > src/target.txt
printf 'target.txt' > src/alias
printf 'old\n' > src/other.txt
cd repo || exit 2
"$M" init >/dev/null 2>&1 || fail init
"$M" snapshot --agent setup ../src >/dev/null 2>&1 || fail snapshot
"$M" workspace new seed --base head >/dev/null 2>&1 || fail 'seed workspace'
chmod +x ws/seed/run.sh
rm ws/seed/alias
ln -s target.txt ws/seed/alias
"$M" land --agent setup --intent 'seed modes' seed >/dev/null 2>&1 || fail 'seed land'
"$M" workspace new victim --base head >/dev/null 2>&1 || fail 'victim workspace'
"$M" workspace new writer --base head >/dev/null 2>&1 || fail 'writer workspace'
[ -x ws/victim/run.sh ] && [ -L ws/victim/alias ] || fail 'vacuous: base modes missing'
chmod -x ws/victim/run.sh
rm ws/victim/alias
printf 'target.txt' > ws/victim/alias
cp ws/victim/run.sh "$T/run.before"
printf 'new\n' > ws/writer/other.txt
"$M" land --agent writer --intent 'unrelated bytes' writer >/dev/null 2>&1 || fail 'unrelated land'
"$M" refresh victim >"$T/reply" 2>&1 || fail 'refresh did not exit 0'
cmp ws/victim/run.sh "$T/run.before" >/dev/null || fail 'run.sh bytes changed'
# A setup error must never count as a reproduced mode loss.
[ "$(cat ws/victim/target.txt)" = 'untouched target' ] || fail 'target bytes changed'
# C3 permits a recovery copy. Do not call an edit lost if one has its bytes AND kind.
python3 - "$T/run.before" <<'PYCHECK'
from pathlib import Path
import sys
root=Path('ws/victim');side=root/'.mochi/conflicts'
copies=list(side.rglob('*')) if side.exists() else []
def preserved(original,data):
    return any(p.is_file() and not p.is_symlink() and not (p.stat().st_mode & 0o111)
               and p.read_bytes()==data for p in [original,*copies])
bad=[]
if not preserved(root/'run.sh',Path(sys.argv[1]).read_bytes()):
    bad.append('own chmod -x was lost: run.sh is executable again, with no plain recovery copy')
if not preserved(root/'alias',b'target.txt'):
    bad.append('own link-to-plain edit was lost: alias is a symlink again, with no plain recovery copy')
for line in bad: print('  '+line)
if bad:
    print('REPRODUCED: refresh exits 0 and loses uncommitted mode edits while main changes only other.txt')
    sys.exit(1)
print('ok: refresh preserves local mode edits across an unrelated main change')
PYCHECK
