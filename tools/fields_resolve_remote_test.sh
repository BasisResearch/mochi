#!/bin/sh
# End-to-end check of C15c (b2) (spec/Mochi/Fields/ResolvePlan.lean, Main.lean
# `typedFollowUp`): `mochi land --remote` resolves a landing whose only
# conflicts are typed files (lean-toolchain, lake-manifest.json) whose fields
# merge cleanly, and leaves every other landing as it was.
#
#   * identical manifest bumps: the second landing is resolved, main has the
#     bump in Lake's own layout, and nothing is open;
#   * identical toolchain bumps: the same;
#   * the same dependency to different revisions: a field conflict, left open;
#   * a typed conflict together with a conflict in a Lean file: left open;
#   * MOCHI_TYPED_RESOLVE=0, and --json: left open (the JSON reply carries
#     field_merged for the caller).
#
# Usage: tools/fields_resolve_remote_test.sh (after `lake build mochi mochid`).
set -e
R=$(cd "$(dirname "$0")/.." && pwd); B=$R/spec/.lake/build/bin; M=$B/mochi
T=$(mktemp -d)
PID=; trap '[ -n "$PID" ] && kill $PID; rm -rf "$T"' EXIT
fail() { echo "FAIL: $1"; exit 1; }
has() { printf '%s\n' "$1" | grep -q -- "$2" || fail "expected '$2' in: $1"; }
# C27-R-daemon-crash-flake: a port from `$$ % 20000` can already be in use, and a
# daemon that fails to bind is not noticed -- the client then talks to whatever else
# holds the port. Ask the kernel for a free one instead.
PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT

man() {
  printf '{"version": "1.1.0",\n "packagesDir": ".lake/packages",\n "packages":\n [{"url": "https://github.com/x/batteries",\n   "type": "git",\n   "subDir": null,\n   "rev": "%s",\n   "name": "batteries",\n   "inputRev": "main"},\n  {"url": "https://github.com/x/plausible",\n   "type": "git",\n   "subDir": null,\n   "rev": "%s",\n   "name": "plausible",\n   "inputRev": "main"}],\n "name": "spec",\n "lakeDir": ".lake"}\n' "$1" "$2"
}

# one server store per scenario, served on its own port
serve() {
  [ -n "$PID" ] && kill $PID && wait $PID 2>/dev/null || true
  PORT=$(python3 "$R/tools/remote/free_port.py"); URL=http://127.0.0.1:$PORT
  rm -rf "$T/$1"; mkdir -p "$T/$1/S" "$T/$1/C" "$T/$1/src"; cd "$T/$1"
  man aaaa bbbb > src/lake-manifest.json
  echo 'leanprover/lean4:v4.34.1' > src/lean-toolchain
  printf 'def a : Nat := 1\n' > src/A.lean
  (cd S && $M init >/dev/null && $M snapshot --agent setup ../src >/dev/null)
  python3 "$R/tools/remote/inetd.py" "$B/mochid" "$T/$1/S" $PORT > inetd.log 2>&1 & PID=$!
  for i in $(seq 100); do grep -q ready inetd.log 2>/dev/null && break; sleep 0.1; done
  cd C
  $M workspace new one --base 1 --remote $URL >/dev/null
  $M workspace new two --base 1 --remote $URL >/dev/null
}
mainshow() { out=$(cd ../S && $M show "$1" 2>&1); }
run() { set +e; out=$("$@" --remote $URL 2>&1); rc=$?; set -e; }
# open flag lines only (not C31-G10's "nothing open: N resolved flag(s) hidden")
open_items() { $M conflicts --remote $URL 2>&1 | grep -c "; open$" || true; }

# ---- identical manifest bumps: resolved, Lake's layout kept ----
serve samerev
man 9999 bbbb > ws/one/lake-manifest.json
man 9999 bbbb > ws/two/lake-manifest.json
printf 'def b : Nat := 2\n' > ws/two/B.lean
run $M land one; [ "$rc" = 0 ] || fail "one: exit $rc: $out"
run $M land two
has "$out" 'flags: conflicted'
# either route resolves identical bumps: the reply's field merge (C15c-R2, first since 282) or the sides
printf '%s' "$out" | grep -q -e 'merge cleanly by field (C15c/C15d); resolving' -e 'a typed conflict that is not real' ||
  fail "samerev: no typed follow-up: $out"
[ "$rc" = 0 ] || fail "samerev: expected the follow-up to resolve, exit $rc: $out"
[ "$(open_items)" = 0 ] || fail "samerev: items still open: $($M conflicts --remote $URL)"
mainshow lake-manifest.json
[ "$out" = "$(man 9999 bbbb)" ] || fail "samerev: main's manifest is not the bump in Lake's layout: $out"
mainshow B.lean; has "$out" 'def b'
[ -z "$(ls -d ws/two-typed-* 2>/dev/null)" ] || fail "samerev: the temporary workspace is still there"

# ---- identical toolchain bumps ----
serve samechain
echo 'leanprover/lean4:v4.37.0' > ws/one/lean-toolchain
echo 'leanprover/lean4:v4.37.0' > ws/two/lean-toolchain
run $M land one
run $M land two
[ "$rc" = 0 ] || fail "samechain: exit $rc: $out"
[ "$(open_items)" = 0 ] || fail "samechain: items still open"
mainshow lean-toolchain; [ "$out" = 'leanprover/lean4:v4.37.0' ] || fail "samechain: $out"

# ---- the same dependency to different revisions: a real conflict, left open ----
serve samedep
man eeee bbbb > ws/one/lake-manifest.json
man ffff bbbb > ws/two/lake-manifest.json
run $M land one
run $M land two
[ "$rc" = 3 ] || fail "samedep: expected exit 3, got $rc: $out"
has "$out" 'field conflict: lake-manifest.json packages.batteries.rev'
printf '%s' "$out" | grep -q 'not real' && fail "samedep: the follow-up ran"
[ "$(open_items)" != 0 ] || fail "samedep: nothing open"

# ---- a typed conflict and a Lean conflict: left open ----
serve mixed
man 9999 bbbb > ws/one/lake-manifest.json; printf 'def a : Nat := 10\n' > ws/one/A.lean
man 9999 bbbb > ws/two/lake-manifest.json; printf 'def a : Nat := 20\n' > ws/two/A.lean
run $M land one
run $M land two
[ "$rc" = 3 ] || fail "mixed: expected exit 3, got $rc: $out"
printf '%s' "$out" | grep -q 'not real' && fail "mixed: the follow-up ran"

# ---- turned off, and --json: left open ----
serve off
man 9999 bbbb > ws/one/lake-manifest.json
man 9999 bbbb > ws/two/lake-manifest.json
run $M land one
set +e; out=$(MOCHI_TYPED_RESOLVE=0 $M land two --remote $URL 2>&1); rc=$?; set -e
[ "$rc" = 3 ] || fail "off: expected exit 3, got $rc: $out"
serve json
man 9999 bbbb > ws/one/lake-manifest.json
man 9999 bbbb > ws/two/lake-manifest.json
run $M land one
run $M land two --json
[ "$rc" = 3 ] || fail "json: expected exit 3, got $rc: $out"
has "$out" '"field_merged":\[{"path":"lake-manifest.json"'

echo "typed follow-up resolve: ok"
