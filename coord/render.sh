#!/bin/sh
# Refresh the Mochi map: snapshot the board, render with the change log.
cd "$(dirname "$0")" || exit 1
python3 tracker.py
mkdir -p history
last=$(ls history/tasks-*.json 2>/dev/null | tail -1)
if [ -z "$last" ] || ! cmp -s "$last" tasks.json; then cp tasks.json "history/tasks-$(date +%Y%m%d-%H%M).json"; fi
python3 ~/.local/share/skills/verified-fleet/render_map.py map-data.js tasks.json ../map/index.html metrics.json ../facts.md history
