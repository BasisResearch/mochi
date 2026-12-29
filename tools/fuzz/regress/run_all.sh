#!/bin/sh
# Mandatory pre-landing gate. Rebuild, then run every regression serially on
# private stores. A known failure must still reproduce its bug; XPASS is red.
set -eu
LC_ALL=C; export LC_ALL
# systemd sets this for every child of a service, mosshi-run sessions included. The statement
# checker reads it as "a unit started me" and calls the real systemd-run, which waits on a
# password prompt and fails its 5 s cases (USE-suite-under-mosshi-run).
unset INVOCATION_ID
RG_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
RG_ROOT=$(CDPATH= cd -- "$RG_DIR/../../.." && pwd)
RG_WORK=$(mktemp -d)
trap 'rm -rf "$RG_WORK"' 0
trap 'exit 130' INT
trap 'exit 143' TERM
if [ "$#" != 0 ]; then
  echo 'usage: tools/fuzz/regress/run_all.sh (builds spec/.lake/build/bin/mochi and mochid)' >&2
  exit 2
fi

# Validate the allowlist before building. Missing/renamed scripts and duplicate
# rows must not silently turn a known regression into a skipped one. Each refusal says
# WHICH rule the row broke: an entry written as a path (tools/fuzz/regress/x.sh rather
# than x.sh) made this exit before it ran anything, and "invalid/duplicate" did not say
# why, so the whole suite was red on head while the row sat there (C27-R-refresh-drops-modes).
if ! awk '
  /^[[:space:]]*#/ || NF == 0 { next }
  NF != 2 {
      print "known-failing line " NR ": want exactly two tab-separated fields, script<TAB>item" > "/dev/stderr"
      bad=1; next
    }
  $1 !~ /^[A-Za-z0-9_][A-Za-z0-9_.-]*[.]sh$/ {
      n = split($1, part, "/")
      if (n > 1)
        print "known-failing line " NR ": unknown script name \"" $1 "\"; name it \"" part[n] \
          "\", its bare file name beside this list, not a path" > "/dev/stderr"
      else
        print "known-failing line " NR ": unknown script name \"" $1 \
          "\"; a regression is named by a file ending in .sh" > "/dev/stderr"
      bad=1; next
    }
  $2 !~ /^[A-Za-z0-9_][A-Za-z0-9_.-]*$/ {
      print "known-failing line " NR ": unknown board item \"" $2 "\"" > "/dev/stderr"; bad=1; next
    }
  $1 == "run_all.sh" {
      print "known-failing line " NR ": run_all.sh is the runner, not a regression" > "/dev/stderr"
      bad=1; next
    }
  seen[$1]++ {
      print "known-failing line " NR ": duplicate entry for " $1 > "/dev/stderr"; bad=1; next
    }
  { print $1, $2 }
  END { exit bad }
' "$RG_DIR/known-failing.tsv" >"$RG_WORK/known"; then
  exit 1
fi
while read -r RG_NAME RG_BUG; do
  if [ ! -f "$RG_DIR/$RG_NAME" ] || [ ! -f "$RG_ROOT/coord/tasks/$RG_BUG.json" ]; then
    echo "FAIL: stale known-failing entry: $RG_NAME ($RG_BUG); script or bug item missing" >&2
    exit 1
  fi
done <"$RG_WORK/known"

# Build what the regressions ACTUALLY need, not just the two binaries. Three of
# them run the box statement checker, which spawns `leanfacts` (its own lean_exe
# target, not pulled in by `mochi mochid`), and others run a tools/*.lean through
# `lake env lean --run`, which needs the library's oleans -- `Mochi` and friends
# are default targets and are not built by naming the executables either. On a
# pristine checkout the missing pieces made statement_check.sh fail 12 of its 13
# cases, with the failure surfacing deep inside Python as a missing-file error
# rather than as "this was never built" (itemsc found it; the checker's own
# FAILED line, added in 1956, is what made it legible).
echo 'fuzz regressions: building current mochi, mochid, leanfacts and the libraries (6 Lean threads)'
if ! (cd "$RG_ROOT/spec" && env LEAN_NUM_THREADS=6 nice lake build mochi mochid leanfacts \
        && env LEAN_NUM_THREADS=6 nice lake build) >"$RG_WORK/build.log" 2>&1; then
  cat "$RG_WORK/build.log" >&2
  echo 'FAIL: regression binaries did not build; no regressions were run' >&2
  exit 1
fi
RG_M=$RG_ROOT/spec/.lake/build/bin/mochi
RG_D=$RG_ROOT/spec/.lake/build/bin/mochid
RG_LF=$RG_ROOT/spec/.lake/build/bin/leanfacts
# The build above succeeded, so any of these that EXISTS is current. Restore the exec bit before
# testing for it: something on this box clears it on these binaries (C31-R-refresh-clears-
# untracked-exec, root cause still unknown), and `lake` only sets 755 when it actually LINKS, so
# an up-to-date binary keeps whatever mode it was left in. Without this the next check reports
# "leanfacts did not build" when leanfacts is present and current but 644 -- a false build
# failure that aborts the whole suite and so wedges every deploy. That happened: the 04:47
# clearing left leanfacts at 644 and this gate refused to run a single regression.
# Every program in the build's bin/, not just the three checked below: regressions also spawn
# cove-link, confprof and mogi, and `mosshi_run.sh` fails with "cove-link: Permission denied"
# when that one is 644. Anything here was produced by the build that just succeeded.
for RG_X in "$RG_ROOT"/spec/.lake/build/bin/*; do
  case "$RG_X" in *.hash|*.rsp|*.trace|'*') continue ;; esac
  [ -f "$RG_X" ] && [ ! -x "$RG_X" ] && chmod +x "$RG_X" 2>/dev/null
done
if [ ! -x "$RG_LF" ]; then
  echo 'FAIL: leanfacts did not build, and three regressions spawn it' >&2
  exit 1
fi
if [ ! -x "$RG_M" ] || [ ! -x "$RG_D" ]; then
  echo 'FAIL: build did not produce executable mochi and mochid' >&2
  exit 1
fi

# PER-GATE CHECKPOINTING, keyed by the CONTENT HASH of the tree under test.
#
# The auto-merge's join runs this whole suite on the joined tree, and on 2026-12-24 it was
# KILLED at its 30 min TimeoutStartSec partway through -- 31 min of CPU and a complete set
# of finished gates, thrown away, and the retry started again from nothing. With a
# checkpoint a kill costs only the gate that was in flight.
#
# Keyed by CONTENT, not by (baseline, heads): a verdict carried over to a tree that is not
# byte-identical would certify something that was never tested. Any difference in the
# tree -- a different merge resolution, a regenerated file -- gives a different key and
# the checkpoint is simply ignored. .lake and .mochi are excluded: build output and store
# metadata are not what the gates test, and including them would change the key on every
# rebuild and make the checkpoint useless.
#
# Opt-in: without MOCHI_REGRESS_CHECKPOINT nothing is read or written and this behaves
# exactly as it did. checked_merge.py sets it for the join, which is where kills happen.
RG_CKPT=${MOCHI_REGRESS_CHECKPOINT:-}
RG_TREE=
if [ -n "$RG_CKPT" ]; then
  RG_TREE=$(cd "$RG_ROOT" && find . -type f \
      ! -path './spec/.lake/*' ! -path './.mochi/*' ! -path '*/__pycache__/*' \
      -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -d' ' -f1)
  if [ -z "$RG_TREE" ]; then
    echo 'FAIL: could not hash the tree for the checkpoint; refusing to reuse anything' >&2
    exit 1
  fi
  if [ -f "$RG_CKPT" ] && [ "$(head -1 "$RG_CKPT" 2>/dev/null)" = "tree $RG_TREE" ]; then
    echo "fuzz regressions: resuming from $RG_CKPT ($(grep -cE '^(done|xfail) ' "$RG_CKPT" 2>/dev/null) gate(s) already finished on this exact tree)"
  else
    printf 'tree %s\n' "$RG_TREE" > "$RG_CKPT"
    echo "fuzz regressions: checkpointing to $RG_CKPT (tree ${RG_TREE%"${RG_TREE#??????????}"}...)"
  fi
fi
RG_PASS=0; RG_EXPECTED=0; RG_FAIL=0; RG_TOTAL=0
for RG_SCRIPT in "$RG_DIR"/*.sh; do
  [ -f "$RG_SCRIPT" ] || continue
  RG_NAME=${RG_SCRIPT##*/}
  [ "$RG_NAME" != run_all.sh ] || continue
  RG_TOTAL=$((RG_TOTAL + 1))
  RG_BUG=$(awk -v script="$RG_NAME" '$1 == script { print $2 }' "$RG_WORK/known")
  # Already finished on this exact tree: nothing it could say would be new. A pass and a
  # registered reproduction are recorded SEPARATELY and replayed into their own branch --
  # counting an expected failure as a pass would both miscount the tally and hide an XPASS,
  # which this suite treats as red.
  if [ -n "$RG_CKPT" ] && grep -qx "done $RG_NAME" "$RG_CKPT" 2>/dev/null; then
    echo "PASS: $RG_NAME (checkpointed)"
    RG_PASS=$((RG_PASS + 1))
    continue
  fi
  if [ -n "$RG_CKPT" ] && grep -qx "xfail $RG_NAME" "$RG_CKPT" 2>/dev/null; then
    echo "still failing as expected: $RG_NAME ($RG_BUG) (checkpointed)"
    RG_EXPECTED=$((RG_EXPECTED + 1))
    continue
  fi
  RG_CODE=0
  # Time every gate. The suite grew past the auto-merge's 30 min TimeoutStartSec on
  # 2026-12-24 and the join was KILLED partway through, throwing away a complete run --
  # and nothing recorded where the time went, so the first question (which gates cost it?)
  # could not be answered from any existing output.
  RG_T0=$(date +%s)
  # Never inherit a production remote, token or automatic upgrade into fixtures.
  # MOCHI_AUTOMATION joined the list on 2026-12-25: `mochi-suite-check` sets it for its OWN
  # checkout, so every gate the per-head suite ran inherited it, and auto_lane.sh,
  # wsnew_adopts_id.sh and wsrm_discards_unlanded.sh are about exactly that marker -- each
  # PASSES on its own and FAILS with MOCHI_AUTOMATION=1 set. cheap_lane_test.sh already
  # unset it by hand, which is the sign it should always have been here.
  (unset MOCHI_REMOTE MOCHI_TOKEN MOCHI_AUTO_UPGRADE MOCHI_UPGRADED MOCHI_MAPPED MOCHI_FOOTPRINT MOCHID_FOOTPRINT MOCHI_AUTOMATION
   sh "$RG_SCRIPT" "$RG_M" "$RG_D") >"$RG_WORK/case.log" 2>&1 || RG_CODE=$?
  RG_SECS=$(( $(date +%s) - RG_T0 ))
  printf '%s %s\n' "$RG_SECS" "$RG_NAME" >> "$RG_WORK/times"
  if [ -n "$RG_BUG" ]; then
    if [ "$RG_CODE" = 1 ] && grep -q '^REPRODUCED:' "$RG_WORK/case.log"; then
      echo "still failing as expected: $RG_NAME ($RG_BUG) (${RG_SECS}s)"
      # Also final for this tree: it reproduced the bug it is registered for.
      [ -n "$RG_CKPT" ] && printf 'xfail %s\n' "$RG_NAME" >> "$RG_CKPT"
      RG_EXPECTED=$((RG_EXPECTED + 1))
      continue
    fi
    if [ "$RG_CODE" = 0 ]; then
      echo "FAIL: known regression now PASSES: $RG_NAME ($RG_BUG); remove its known-failing entry" >&2
    else
      echo "FAIL: known regression did not reproduce its bug: $RG_NAME ($RG_BUG), exit $RG_CODE" >&2
    fi
  elif [ "$RG_CODE" = 0 ]; then
    echo "PASS: $RG_NAME (${RG_SECS}s)"
    [ -n "$RG_CKPT" ] && printf 'done %s\n' "$RG_NAME" >> "$RG_CKPT"
    RG_PASS=$((RG_PASS + 1))
    continue
  else
    echo "FAIL: unexpected regression failure: $RG_NAME, exit $RG_CODE" >&2
  fi
  cat "$RG_WORK/case.log" >&2
  RG_FAIL=$((RG_FAIL + 1))
done
if [ -s "$RG_WORK/times" ]; then
  echo "fuzz regressions: total $(awk '{s+=$1} END {print s}' "$RG_WORK/times")s; slowest gates:"
  sort -rn "$RG_WORK/times" | head -10 | while read -r RG_S RG_N; do
    printf '  %6ss  %s\n' "$RG_S" "$RG_N"
  done
fi
if [ "$RG_TOTAL" = 0 ]; then
  echo 'FAIL: no regression scripts found' >&2
  exit 1
fi
echo "fuzz regressions: $RG_PASS passed, $RG_EXPECTED still failing as expected, $RG_FAIL failed"
[ "$RG_FAIL" = 0 ]
