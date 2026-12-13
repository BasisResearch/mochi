#!/bin/sh
# Refresh the Mochi map: assemble the board from coord/tasks/, snapshot it,
# render with the change log.
#
# The board is one file per item (coord/tasks/<ID>.json, tools/board.py). The
# assembled board is never written into the repository: Mochi lands every file
# it finds in a workspace, so a generated copy here would be a hot file again
# and the tree conflict that froze the fleet on 2026-12-11 could come back. It
# goes to a temporary directory instead, next to a copy of task_history.json,
# which the renderer reads from beside the board it is given.
set -e
export PYTHONDONTWRITEBYTECODE=1   # no .pyc in the tree: Mochi would land it
cd "$(dirname "$0")" || exit 1
B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
python3 ../tools/board.py check tasks
python3 ../tools/board.py assemble tasks "$B/tasks.json"
[ -f task_history.json ] && cp task_history.json "$B/" || true
python3 tracker.py
mkdir -p history
last=$(ls history/tasks-*.json 2>/dev/null | tail -1)
if [ -z "$last" ] || ! cmp -s "$last" "$B/tasks.json"; then cp "$B/tasks.json" "history/tasks-$(date +%Y%m%d-%H%M).json"; fi
python3 ~/.local/share/skills/verified-fleet/render_map.py map-data.js "$B/tasks.json" ../map/index.html metrics.json ../facts.md history
