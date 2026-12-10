#!/bin/bash
# E2-iso apply (2026-12-10, e2-pfr). Backup first; restore with $B/restore.sh.
set -euo pipefail
S=$(dirname "$(realpath "$0")"); B=/root/e2iso-backup-20261210
[ -e $B ] && { echo "backup $B exists; refusing"; exit 1; }
mkdir -p $B
# --- backups
cp -a /etc/mochi-evals $B/mochi-evals
nft list ruleset > $B/nft-ruleset.before
iptables-save > $B/iptables.before 2>/dev/null || true
while read -r t; do [ -e "$t" ] && getfacl -p "$t" 2>/dev/null; done < $S/targets.txt > $B/acl.before
for d in /home/evals/e1runs/*/; do d=${d%/}; [ -e $d/finish.done -o -e $d/finished ] && stat -c '%U:%G %a %n' $d; done > $B/rundirs.before
cp -a /srv/e2/finish.sh $B/finish.sh
cp -a /srv/e2/harness/tools/experiment/prepare_run.py $B/prepare_run.e2.py
cp -a /srv/e1/tools/experiment/prepare_run.py $B/prepare_run.e1.py
cp $S/targets.txt $B/targets.txt
cp $S/restore.sh $B/restore.sh; chmod 700 $B $B/restore.sh
# --- 1. web tools and MCP servers denied in every arm's settings
for f in /etc/mochi-evals/arm-*.json; do python3 - "$f" <<'PY'
import json, sys
p = sys.argv[1]; s = json.load(open(p))
deny = s.setdefault("permissions", {}).setdefault("deny", [])
for r in ["WebFetch", "WebSearch", "mcp__claude_ai_Claude_Docs", "mcp__claude_ai_Google_Calendar",
          "mcp__claude_ai_Nextcloud", "mcp__claude_ai_Gmail", "mcp__claude_ai_Google_Drive",
          "mcp__claude_ai_Slack", "mcp__claude-artifacts", "mcp__easel"]:
    if r not in deny: deny.append(r)
s["enableAllProjectMcpServers"] = False
json.dump(s, open(p, "w"), indent=2); open(p, "a").write("\n")
PY
done
# --- 2. egress allowlist for uid evals only
install -m 644 $S/egress.nft /etc/mochi/e2iso-egress.nft
install -m 644 $S/e2iso-egress.service /etc/systemd/system/e2iso-egress.service
systemctl daemon-reload; systemctl enable --now e2iso-egress.service
# --- 3. held-out copies and oracles unreadable to evals
while read -r t; do [ -e "$t" ] && setfacl -m u:evals:--- "$t"; done < $S/targets.txt
for d in /srv/e2/tasks/*/; do for x in orig store-orig; do [ -e $d$x ] && { getfacl -p $d$x >> $B/acl.before; setfacl -m u:evals:--- $d$x; echo $d$x >> $B/targets.txt; }; done; done
# --- 3b. launch with no MCP servers (both harness copies; patched in place, nothing else changes)
for f in /srv/e2/harness/tools/experiment/prepare_run.py /srv/e1/tools/experiment/prepare_run.py; do python3 - "$f" <<'PY'
import sys, pathlib
p = pathlib.Path(sys.argv[1]); s = p.read_text()
old = "f\"PYTEST_ADDOPTS='-p no:cacheprovider' agent-profile run {profile} \""
new = "f\"PYTEST_ADDOPTS='-p no:cacheprovider' ENABLE_CLAUDEAI_MCP_SERVERS=false agent-profile run {profile} --strict-mcp-config \""
if new not in s:
    assert s.count(old) == 1, p
    p.write_text(s.replace(old, new))
PY
done
# --- 3c. finish.sh locks the run when it is graded and metered
grep -q "e2iso lock" /srv/e2/finish.sh || sed -i 's#^echo FINISHED > $R/finish.done#echo FINISHED > $R/finish.done\nchown root:root $R \&\& chmod 700 $R   \# e2iso lock: no later run reads this one#' /srv/e2/finish.sh
# --- 4. finished runs locked (a later run must not read an earlier run's solutions)
while read -r own mode d; do chown root:root "$d"; chmod 700 "$d"; done < $B/rundirs.before
echo "applied; backup and restore.sh in $B"
