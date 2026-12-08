#!/usr/bin/env bash
# Run the browser benchmark headless in Chrome and Firefox, each config in a
# fresh browser. Env: BROWSERS, CHROME_FLAGS (e.g. --js-flags=--stack-size=N), TAG.
# usage: run-browsers.sh WWW_DIR RESULTS [PORT]
set -uo pipefail
WWW=$1; RES=$2; PORT=${3:-8765}; HERE=$(cd "$(dirname "$0")" && pwd)
node "$HERE/serve.mjs" "$WWW" "$PORT" "$RES" & SRV=$!
trap 'kill $SRV 2>/dev/null' EXIT
sleep 1
CHROME="/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
FIREFOX="/Applications/Firefox.app/Contents/MacOS/firefox"
for b in ${BROWSERS:-chrome firefox}; do for mode in ${MODES:-ck full}; do for where in main worker; do
  n=$(wc -l < "$RES" 2>/dev/null || echo 0)
  prof=$(mktemp -d)
  url="http://127.0.0.1:$PORT/index.html?mode=$mode&where=$where&tag=${TAG:-default}"
  if [[ $b == chrome ]]; then
    "$CHROME" --headless=new --disable-gpu --no-first-run --no-default-browser-check ${CHROME_FLAGS:-} --user-data-dir="$prof" "$url" >/dev/null 2>&1 & P=$!
  else
    "$FIREFOX" --headless --no-remote --profile "$prof" "$url" >/dev/null 2>&1 & P=$!
  fi
  for i in $(seq 1 240); do
    sleep 0.5
    [[ $(wc -l < "$RES" 2>/dev/null || echo 0) -gt $n ]] && break
  done
  [[ $(wc -l < "$RES" 2>/dev/null || echo 0) -gt $n ]] || echo "{\"browser\":\"$b\",\"mode\":\"$mode\",\"where\":\"$where\",\"error\":\"timeout (no result in 120 s)\"}" >> "$RES"
  kill $P 2>/dev/null; sleep 1; pkill -f "$prof" 2>/dev/null; rm -rf "$prof"
  echo "$b $mode $where done"
done; done; done
