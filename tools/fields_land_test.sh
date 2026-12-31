#!/bin/sh
# A stale typed edit is private even when the other writer made a compatible edit.
. "$(dirname "$0")/fuzz/checked_store.sh"
set -e
B=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin; M=$B/mochi
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
# a manifest in the pretty-printed form Lake itself writes (so the typed read
# goes through `manifestOfFile`, which strips the whitespace and then checks
# the file against the canonical encoding of what it parsed).
# $1 batteries rev, $2 plausible rev
man() {
  printf '{"version": "1.1.0",\n "packagesDir": ".lake/packages",\n "packages":\n [{"url": "https://github.com/x/batteries",\n   "type": "git",\n   "subDir": null,\n   "rev": "%s",\n   "name": "batteries",\n   "inputRev": "main"},\n  {"url": "https://github.com/x/plausible",\n   "type": "git",\n   "subDir": null,\n   "rev": "%s",\n   "name": "plausible",\n   "inputRev": "main"}],\n "name": "spec",\n "lakeDir": ".lake"}\n' "$1" "$2"
}

# a canonical (whitespace-free) manifest, which `manifestOf` also reads
canonman() {
  printf '{"version":"1.1.0","packagesDir":".lake/packages","name":"spec","lakeDir":".lake","packages":[{"url":"https://github.com/x/batteries","rev":"%s","name":"batteries","inputRev":"main"}]}' "$1"
}

cd "$T"
mkdir src
man aaaa bbbb >src/lake-manifest.json
echo 'leanprover/lean4:v4.34.1' >src/lean-toolchain
echo 'def a : Nat := 1' >src/A.lean
checked_store "$M" . src
for w in one diffdeps samedep same added toolchain mixed invalid plain canonical; do
  "$M" workspace new "$w" --base 1
done
man cccc bbbb >ws/one/lake-manifest.json
echo 'leanprover/lean4:v4.35.0' >ws/one/lean-toolchain
"$M" land one --json >reply
grep -Fq '"field_conflicts":[]' reply
man aaaa dddd >ws/diffdeps/lake-manifest.json
man eeee bbbb >ws/samedep/lake-manifest.json
man cccc bbbb >ws/same/lake-manifest.json
canonman aaaa >ws/added/lake-manifest.json
canonman cccc >ws/canonical/lake-manifest.json
echo invalid >ws/invalid/lake-manifest.json
for w in diffdeps samedep same added invalid canonical; do
  stale_proposal "$M" . "$w" lake-manifest.json --json
  stale_proposal "$M" . "$w" lake-manifest.json
done
for w in toolchain mixed; do echo 'leanprover/lean4:v4.36.0' >"ws/$w/lean-toolchain"; done
man ffff bbbb >ws/mixed/lake-manifest.json
for w in toolchain mixed; do stale_proposal "$M" . "$w" lean-toolchain; done
"$M" proposal file "$proposal" lake-manifest.json | cmp - ws/mixed/lake-manifest.json
"$M" show lake-manifest.json | cmp - ws/one/lake-manifest.json
"$M" show lean-toolchain | cmp - ws/one/lean-toolchain
echo 'def a : Nat := 2' >ws/plain/A.lean
stale_proposal "$M" . plain A.lean
"$M" refresh plain
"$M" land plain --json >reply
grep -Fq '"field_conflicts":[]' reply
grep -Fq '"field_unparsed":[]' reply
"$M" show A.lean | cmp - ws/plain/A.lean
# Incorporate both changes only after inspecting and updating the workspace.
"$M" workspace new reviewed --base head
man cccc dddd >ws/reviewed/lake-manifest.json
"$M" land reviewed
"$M" show lake-manifest.json | cmp - ws/reviewed/lake-manifest.json
echo "typed proposals: ok"
