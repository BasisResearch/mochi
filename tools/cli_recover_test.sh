#!/bin/sh
# End-to-end check of the store protocol in the `mochi` shell (Main.lean):
# `mochi recover` drops a torn tail on either file and leaves exactly the valid
# frames; recovery is idempotent; a leftover .tmp is handled; a missing store
# is created by `recover`/`init` and refused by other commands; an ordinary
# command recovers a torn store or a leftover `dirty` marker by itself; `init`
# keeps an existing store. Usage: tools/cli_recover_test.sh (after `lake build mochi`).
. "$(dirname "$0")/fuzz/checked_store.sh"
set -e
M=$(cd "$(dirname "$0")/../spec" && pwd)/.lake/build/bin/mochi
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; cd "$T"
mkdir w; printf 'hello\nworld\n' > w/a.txt
checked_store "$M" . w
$M workspace new writer --base head >/dev/null
printf 'hello\nthere\nworld\n' > ws/writer/a.txt; $M land writer >/dev/null
cp .mochi/log log.good; cp .mochi/objects objects.good
printf '\005abc' >> .mochi/log; printf '\011xy' >> .mochi/objects
$M recover >/dev/null
cmp -s .mochi/log log.good && cmp -s .mochi/objects objects.good || { echo "FAIL: files"; exit 1; }
$M log >/dev/null
$M recover >/dev/null; cmp -s .mochi/log log.good || { echo "FAIL: idempotence"; exit 1; }
# a crashed recovery: leftover .tmp files and the marker
printf junk > .mochi/log.tmp; printf junk > .mochi/objects.tmp; touch .mochi/dirty
$M recover >/dev/null; cmp -s .mochi/log log.good || { echo "FAIL: leftover tmp"; exit 1; }
[ ! -e .mochi/log.tmp ] && [ ! -e .mochi/objects.tmp ] || { echo "FAIL: tmp left"; exit 1; }
rm -rf .mochi; $M recover >/dev/null; [ -f .mochi/log ] && [ -f .mochi/objects ] || { echo "FAIL: create"; exit 1; }
rm -rf .mochi
if $M log >/dev/null 2>&1; then echo "FAIL: log without a store"; exit 1; fi
[ ! -e .mochi ] || { echo "FAIL: log created a store"; exit 1; }
printf 'a\n' > w/a.txt; checked_store "$M" . w; cp .mochi/log log.good
printf '\005ab' >> .mochi/log
$M log >/dev/null; cmp -s .mochi/log log.good || { echo "FAIL: command did not recover a torn log"; exit 1; }
touch .mochi/dirty; $M log >/dev/null; [ ! -e .mochi/dirty ] || { echo "FAIL: marker left"; exit 1; }
$M init >/dev/null; cmp -s .mochi/log log.good || { echo "FAIL: init changed the store"; exit 1; }
echo "cli_recover_test: ok"
