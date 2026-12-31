#!/bin/sh
# Typed conflicts never cause an implicit follow-up request or temporary workspace.
. "$(dirname "$0")/fuzz/checked_store.sh"
set -e
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
T=$(mktemp -d)
PID=; trap '[ -n "$PID" ] && kill $PID; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT

man() {
  printf '{"version": "1.1.0",\n "packagesDir": ".lake/packages",\n "packages":\n [{"url": "https://github.com/x/batteries",\n   "type": "git",\n   "subDir": null,\n   "rev": "%s",\n   "name": "batteries",\n   "inputRev": "main"},\n  {"url": "https://github.com/x/plausible",\n   "type": "git",\n   "subDir": null,\n   "rev": "%s",\n   "name": "plausible",\n   "inputRev": "main"}],\n "name": "spec",\n "lakeDir": ".lake"}\n' "$1" "$2"
}

cd "$T"
mkdir S C src
man aaaa bbbb >src/lake-manifest.json
echo 'leanprover/lean4:v4.34.1' >src/lean-toolchain
echo 'def a : Nat := 1' >src/A.lean
checked_store "$M" S src
(cd S && exec "$B/mochid" serve --port "$PORT") >server.log 2>&1 & PID=$!
for i in $(seq 200); do grep -q 'ready on' server.log && break; sleep .1; done
grep -q 'ready on' server.log || fail "daemon not ready"
cd C
for w in one samerev samechain samedep mixed json; do
  "$M" workspace new "$w" --base 1 --remote "$URL"
done
man 9999 bbbb >ws/one/lake-manifest.json
echo 'leanprover/lean4:v4.37.0' >ws/one/lean-toolchain
echo 'def a : Nat := 10' >ws/one/A.lean
"$M" land one --remote "$URL"
for w in samerev mixed json; do man 9999 bbbb >"ws/$w/lake-manifest.json"; done
echo 'def b : Nat := 2' >ws/samerev/B.lean
cp ws/one/lean-toolchain ws/samechain/
man ffff bbbb >ws/samedep/lake-manifest.json
echo 'def a : Nat := 20' >ws/mixed/A.lean
for w in samerev samedep mixed; do
  stale_proposal "$M" ../S "$w" lake-manifest.json --remote "$URL"
done
"$M" proposal file "$proposal" A.lean | cmp - ws/mixed/A.lean
stale_proposal "$M" ../S samechain lean-toolchain --remote "$URL"
stale_proposal "$M" ../S json lake-manifest.json --remote "$URL" --json
test -z "$(find ws -name '*-typed-*')"
"$M" conflicts --json --remote "$URL" | grep -Fq '"open":[]'
for f in A.lean lean-toolchain lake-manifest.json; do
  (cd ../S && "$M" show "$f") | cmp - "ws/one/$f"
done
"$M" workspace new check --base head --remote "$URL"
test ! -e ws/check/B.lean
echo 'typed remote refusals: ok'
