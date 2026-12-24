#!/bin/sh
# C31-R-regress-checkpoint: a KILLED suite run must cost only the gate that was in flight.
#
# The auto-merge's join runs the whole suite on the joined tree. On 2026-12-24 it was
# killed at its 30 min TimeoutStartSec partway through -- 31 minutes of CPU and every
# finished gate thrown away -- and the retry began again from nothing, with the same
# timeout ahead of it. run_all.sh now records each finished gate against the CONTENT HASH
# of the tree it tested, so a rerun on the same tree skips what is done and runs the rest.
#
# Driven against a FAKE tree of stub gates: what is under test is run_all.sh's
# checkpointing, not the real gates, which have their own 56 entries.
set -eu
R=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
ok() { printf '  ok   %s\n' "$1"; }

mkdir -p "$T/tree/tools/fuzz/regress" "$T/tree/spec/.lake/build/bin" "$T/bin"
cp "$R/tools/fuzz/regress/run_all.sh" "$T/tree/tools/fuzz/regress/run_all.sh"
# run_all builds with `lake` and then requires the three binaries; stub all of them.
printf '#!/bin/sh\nexit 0\n' > "$T/bin/lake"; chmod +x "$T/bin/lake"
for b in mochi mochid leanfacts; do printf '#!/bin/sh\nexit 0\n' > "$T/tree/spec/.lake/build/bin/$b"; chmod +x "$T/tree/spec/.lake/build/bin/$b"; done
printf 'v4.29.1\n' > "$T/tree/spec/lean-toolchain"
# run_all validates its known-failing allowlist before running anything, so the fake tree
# needs one. Empty: none of these stub gates is registered as a known failure.
: > "$T/tree/tools/fuzz/regress/known-failing.tsv"
# Each gate records that it RAN, so "skipped" is checkable rather than inferred.
for g in a_first b_slow c_last; do
  cat > "$T/tree/tools/fuzz/regress/$g.sh" <<GATE
#!/bin/sh
echo "$g" >> "\$RAN"
[ "$g" = b_slow ] && [ -n "\${SLOW:-}" ] && sleep 60
exit 0
GATE
  chmod +x "$T/tree/tools/fuzz/regress/$g.sh"
done
CK=$T/ckpt
export PATH="$T/bin:$PATH" RAN="$T/ran" MOCHI_REGRESS_CHECKPOINT="$CK"

# 1. a run killed in the middle keeps what finished
: > "$RAN"
SLOW=1 sh "$T/tree/tools/fuzz/regress/run_all.sh" > "$T/out1" 2>&1 &
pid=$!
i=0
until grep -q '^b_slow$' "$RAN" 2>/dev/null; do
  i=$((i+1)); [ "$i" -lt 600 ] || { kill $pid 2>/dev/null; fail "the slow gate never started"; }; sleep 0.1
done
kill $pid 2>/dev/null; wait $pid 2>/dev/null || :
grep -qx 'done a_first.sh' "$CK" || fail "the finished gate was not checkpointed: $(cat "$CK")"
grep -qx 'done b_slow.sh' "$CK" && fail "the gate that was in flight was checkpointed"
ok "a kill keeps the gate that finished and not the one in flight"

# 2. the rerun skips what finished and runs the rest
: > "$RAN"
sh "$T/tree/tools/fuzz/regress/run_all.sh" > "$T/out2" 2>&1 || fail "the rerun failed: $(tail -3 "$T/out2")"
grep -q 'PASS: a_first.sh (checkpointed)' "$T/out2" || fail "a_first was not skipped: $(cat "$T/out2")"
grep -qx 'a_first' "$RAN" && fail "a_first RAN again although it was checkpointed"
grep -qx 'b_slow' "$RAN" || fail "b_slow did not rerun"
grep -qx 'c_last' "$RAN" || fail "c_last did not run"
ok "the rerun skips the finished gate and runs the rest"

# 3. a DIFFERENT tree ignores the checkpoint entirely -- reuse must never certify a tree
#    that was not tested
: > "$RAN"
printf 'a change to the tree\n' > "$T/tree/tools/changed.txt"
sh "$T/tree/tools/fuzz/regress/run_all.sh" > "$T/out3" 2>&1 || fail "the changed-tree run failed"
grep -q 'checkpointed' "$T/out3" && fail "a checkpoint from a different tree was reused"
for g in a_first b_slow c_last; do
  grep -qx "$g" "$RAN" || fail "$g did not run on the changed tree"
done
ok "a changed tree ignores the checkpoint and runs every gate again"

echo "regress_checkpoint_test: ok"
