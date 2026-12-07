#!/bin/sh
# Land a git branch's work into the canonical Mochi store as the agent's own change
# (C23: the fleet develops in Mochi). For agents that started on git before the switch.
# The branch must contain BASE_GIT, the git commit that Mochi change BASE_CHANGE was synced
# from (`mochi log` on the server shows "sync from git main <sha>"), so the workspace's base
# matches the branch's base and Mochi merges the work with whatever landed since.
# Usage: tools/mochi-land-branch.sh AGENT "INTENT" BASE_CHANGE BASE_GIT [URL]
set -eu
AGENT=$1; INTENT=$2; BASE=$3; BASEGIT=$4; URL=${5:-https://mochi.kirancodes.me}
REPO=$(git rev-parse --show-toplevel); M=${MOCHI_BIN:-$REPO/spec/.lake/build/bin/mochi}
git -C "$REPO" merge-base --is-ancestor "$BASEGIT" HEAD || { echo "merge $BASEGIT into this branch first" >&2; exit 2; }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
"$M" workspace new "$AGENT" --base "$BASE" --remote "$URL" >/dev/null
git -C "$REPO" diff --name-status --no-renames "$BASEGIT" HEAD | while IFS="$(printf '\t')" read -r st path; do
  case "$st" in
    D) rm -f "ws/$AGENT/$path" ;;
    *) mkdir -p "ws/$AGENT/$(dirname "$path")"; git -C "$REPO" show "HEAD:$path" > "ws/$AGENT/$path" ;;
  esac
done
"$M" land --agent "$AGENT" --intent "$INTENT" "$AGENT" --remote "$URL"
