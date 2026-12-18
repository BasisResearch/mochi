# Loaded boot: replay state once and warm flags once

The old default hot boot replayed the full state and certified flags at every
landing, even with a complete saved flags file. Clean loaded boot now selects
`LoadedReplay.fast`, builds state without the per-prefix flags work, and reuses
saved flags or derives the complete table once before listening. The mapped
planner, P5 deadline policy and recovery transitions retain their existing code.

The state replay uses the existing exact object hash cache, reversed log
accumulator and certified shared-history dependency merges. `step_hash`,
`step_eq`, `step_have`, `replay_hash`, `replay_eq`, `load_eq`, `snapshot_eq` and
`fast_eq` are kernel checked using only `propext`, `Classical.choice` and
`Quot.sound`. The complete loader and continuation equations cover arbitrary
object/log byte arrays, including malformed input and every original error.
The snapshot-membership certificate is established internally from the empty
state; it is not an additional input premise. The flags producer retains its
existing successful-load/invariant contract and saved-file shell boundary.

## Same-copy measurements

Frozen production copy: 1,722 landings, 162,669,477 object bytes and 94,583 log
bytes. Both binaries are based on head1771, use loaded mode, `--hot`, one planning
child and the normal default row threshold. The flags fix1760 is present in
both. No artificial zero threshold is used in this comparison. Runs are serial
under the shared Cove lock on aws-dev; these are not box timings.

| Daemon phase | Head1771 | New replay |
| --- | ---: | ---: |
| Cold flags: boot to listener | 99.969 s | 52.638 s |
| Saved flags: boot to listener | 120.474 s | 49.457 s |
| Workspace new | 15.850 s | 13.800 s |
| First refresh | 31.898 s | 28.326 s |
| README landing | 21.360 s | 21.673 s |
| Post-land refresh | 35.716 s | 32.411 s |
| Cold run parent peak RSS | 7,348,880 kB | 7,111,168 kB |
| Cold boot parent peak RSS | 7,292,636 kB | 6,929,752 kB |
| Warm boot parent peak RSS | 7,287,876 kB | 6,890,396 kB |

The new cold daemon logs state replay39.503s (249,596 -> 6,823,604kB),
flags9.470s (6,823,868 -> 6,896,604kB), and about3.7s remaining startup work.
Its warm boot logs state replay45.173s and saved flags3ms. Old cold/warm row
replays take94.807/114.634s. Shared-host variation affects absolute timings;
the landing's1.015x ratio is within that variation, and all other requests improve.

The separate native controls report: old plain state118.863s; old hot
state-and-rows90.007s/7,265,064kB high-water; new state43.945s plus cold
flags9.030s/6,799,580kB. All three produce the same complete271-row,
6,225-byte representation. Total process time includes teardown, so the
phase times, rather than the final process duration, describe startup.

The daemon differential checks3,820 observations with **mismatches 0**: full
refresh and landing replies, object/log bytes, complete flags at readiness and
after landing,3,811 workspace files with modes and symlink targets, plus both
warm tables. The seed is unchanged. The cache extends normally after a landing;
neither refresh rebuilds it. No request is refused in either arm.

## Reproduction and validation

`tools/diag/c31-loaded-boot` contains the native phase profiler and private-copy
daemon comparison. `daemon_pair.py BEFORE AFTER CLIENT SEED OUTPUT` must run
under `/tmp/mochi-footcheck.lock`. It starts and cleans up only its own daemon
processes and never edits the seed or production. `daemon_probe.py` records
per-phase parent/child RSS, full replies and resulting store/workspace bytes.

The startup regression covers forced cold, default cold and saved flags, with
a non-clean concurrent fixture and full reference rows before listening.
All modules and native executables build; eight new standard-axiom audits pass.
Final runtime, statement, text/TCB/board and mandatory fuzz results are
recorded in the companion evidence JSON and board item.

## Legacy parent-cap integration assertion: exact change and strength

This integration catch-up is separate from the boot algorithm. Fresh head1778
includes P5's `C27-R-parent-cap-refusal`: parent plans must be refused without
exiting the daemon, and a late result must be discarded before effects. Its
board item and `coord/C27-R-parent-cap-refusal.md` explicitly require survival,
no late effects and a following accepted request. The legacy limits suite still
required the former exit75 policy. The first fresh-head run failed exactly at
that old expectation after logging a correct request-local refusal. No daemon,
watchdog, deadline or planner implementation is changed to accommodate this test.

The common trigger and refusal assertion are unchanged: the same workspace has
6,000 added files, the daemon runs `--land-hard-ms 150 --plan-in-process`, and
the landing reply must say it exceeded the server's time cap. The old block was:

```sh
start --land-hard-ms 150 --plan-in-process
set +e; out=$(cd C && $M land w --remote $URL 2>&1); set -e
case "$out" in *"exceeded the server's time cap"*) ;; *) fail "big landing cap reply (in-process): $out" ;; esac
sleep 1
kill -0 $DPID 2>/dev/null && fail "the daemon did not stop with a plan running past the cap (in-process)"
grep -q "exceeded the time cap while being planned; exiting" daemon.log || fail "no log of the stop"
cmp -s log.before S/.mochi/log || fail "a capped landing wrote to the log"
start
(cd C && $M land w --remote $URL >/dev/null) || fail "landing after the restart"
echo "landing time cap (in-process): stopped the daemon when still planning; nothing written; the restarted daemon lands it"
```

The revised block in `tools/remote/limits_test.sh` is:

```sh
# C27-R-parent-cap-refusal: preserve the original default-lane trigger, then
# repeat with strict FIFO so the following request is a completion barrier.
for ordering in default fifo; do
  set --
  if [ "$ordering" = fifo ]; then set -- --no-write-lane; fi
  : > daemon.log
  cp S/.mochi/objects objects.before
  start --land-hard-ms 150 --plan-in-process "$@"
  set +e; out=$(cd C && $M land w --remote $URL 2>&1); set -e
  case "$out" in *"exceeded the server's time cap"*) ;; *) fail "big landing cap reply (in-process): $out" ;; esac
  sleep 1
  kill -0 $DPID 2>/dev/null || fail "the daemon stopped for a capped parent plan"
  grep -q "exceeded the time cap while being planned; refused" daemon.log || fail "no parent refusal journal line"
  if grep -q "while being planned; exiting" daemon.log; then fail "parent cap still exits the daemon"; fi
  cmp -s log.before S/.mochi/log || fail "a capped landing wrote to the log"
  cmp -s objects.before S/.mochi/objects || fail "a capped landing wrote objects"
  (cd C && $M workspace new "after-parent-cap-$ordering" --base head --remote $URL >/dev/null) || fail "the daemon did not serve after a capped parent plan"
  # Default checks progress and a finite no-write window. With --no-write-lane,
  # this accepted request cannot overtake the refused job: its original
  # computation has finished, been retired and crossed the completion gate.
  cmp -s log.before S/.mochi/log || fail "a late capped parent result wrote to the log"
  cmp -s objects.before S/.mochi/objects || fail "a late capped parent result wrote objects"
  kill -9 $DPID; DPID=
  echo "parent cap ($ordering): refused, survived, no late writes, following request served"
done
start
(cd C && $M land w --remote $URL >/dev/null) || fail "ordinary landing after the capped parent plan"
echo "landing time cap (in-process): refused, survived, no late writes, served following request; ordinary landing succeeds"
```

The surrounding header/comments now describe request-local refusal rather than
restart. The final healthy landing remains the same operation after restarting
without the deliberately tiny budget; it cannot fit the 150ms cap by design.

Why the revised test is no weaker for P5's intended contract:

* The `default` iteration retains the original 6,000-file workload, 150ms
  budget and `--plan-in-process` invocation. It keeps the same time-cap reply
  and log-byte equality assertions. No threshold is increased.
* The obsolete crash assertion is replaced by P5's required availability
  property: the same daemon must survive one second, beyond its former 500ms
  post-refusal exit delay. A fresh journal must identify this parent refusal
  and must not contain the former exiting line.
* Exact object-byte equality is added to log-byte equality. Both are checked
  before and after a subsequent accepted workspace request on the same daemon.
  Survival alone cannot pass the test. The original healthy landing after
  resetting the cap is retained.
* A second `fifo` iteration adds `--no-write-lane`. Default workspace requests
  may bypass a still-planning ticket, so their success alone is not evidence
  that its computation finished. Strict FIFO prevents that bypass: the commit
  worker must consume the original candidate/completion result before answering
  the following workspace request. The subsequent object/log equality checks
  therefore run after the refused computation has retired. The default case
  remains covered separately.

This does not imply the obsolete requirement that the daemon exit; that is the
behavior P5 fixed. It keeps refusal and data-integrity checks, adds availability
and deterministic late-completion checks, and covers both default and strict
FIFO ordering. These remain integration checks; P5's completion/refusal proofs
and native late-result regressions supply the general correctness argument.
The earlier single-order revised suite passes on1778 and, verbatim against
frozen1771, exits1 exactly at `FAIL: the daemon stopped for a capped parent plan`,
with the old exiting journal line and all preceding child-cap cases passing.
The final strengthened two-order suite passes in both loaded and hot mode on
1778. The same final script, copied verbatim and run with frozen1771 binaries,
exits1 at the expected daemon-death assertion after the earlier child-cap cases
pass. No assertion or allowlist is skipped.

The explicit `--boot-rows-max N` compatibility override is retained. With no explicit override, clean loaded startup takes the measured state-only branch; an explicit positive budget can still request the legacy certified row replay. The startup regression checks that override as well as forced-cold and default-cold/warm paths. Final integration is based on head1797, retaining P5 parent-cap/checked-merge handling and P6b mapped refresh-retreat routes; the successful default boot algorithm measured against1771 is unchanged.

Final gates: all modules/native/default,12 standard-axiom audits (eight replay and four existing-state flags), text0, TCB98/128, board, four startup modes, all five default suites, hot suites, mapped remote, statement/meaning gate and native diagnostic build pass. Against baseline1752, the 11,046 original theorem statements and 173 Spec definitions are unchanged. The exact transitive comparison reports 148 implementation fingerprints changed by intervening peer refinements; `meaning_exact=true` describes comparison exactness, not an empty `meaning_changed` list. The separate comparison against the actual head1797 base is recorded below. Mandatory unmodified fuzz22pass,1existing expected text-scope failure,0unexpected,exit0, with10GB disk guard.

The same final parent-cap script passes in both loaded and hot mode on head1797. Its quoted old and new blocks were checked byte-for-byte against the original1797 file and staged script; the old1771 negative control used that identical staged script. Every existing `spec/Mochi` source file is unchanged against1797; `LoadedReplay.lean` is the sole added library file. The original1797 daemon can be recovered exactly by reversing the boot hunks. The P5 conflicted board file is untouched.

Private raw artifacts and the frozen comparison baseline are retained at `/data/home/kirancodes/Documents/code/mochi-ws/ws/s4p0-loaded-boot/spec/.lake/loaded-boot`; the earlier publication workspace was `s4p0-loaded-boot-head`; the final workspace is `s4p0-loaded-boot1832`.

## Direct comparison with the publication base

The separate head1797 comparison passes for all **11,213 existing theorems** and **173 Spec definitions**: `statements_changed`, `spec_defs_changed`, `meaning_changed` and `approved_changed` are all empty, with `meaning_exact=true`. Exactly the eight `LoadedReplay` proof names are added. The baseline was reconstructed from the fresh1797 checkout by reversing the boot hunks and removing the sole added library file; all pre-existing library files are byte-identical. This isolates this patch from the 148 informational fingerprints in the historical1752 comparison.

All 17 source/build/runtime/statement checks pass. Final mandatory unmodified fuzz: **22 passed, 1 existing expected text-scope failure, 0 unexpected failures, exit0**, with the 10GB disk guard and private4GB scope. No executable source changed after this run. The exact legacy parent-cap assertion changes and their no-weaker safety argument appear above, with both-order loaded/hot passes and the identical-script old-binary negative control.

## Earlier publication refusal at1797

The single `mochi land` attempt from `s4p0-loaded-boot-head` was refused at the server time cap (exit1): **nothing was landed**. The immediately awaited `mochi workspace status` returned0 and confirmed base1797,4 changed and10 added paths,0 removed, all intact. No change number exists for this boot step. The request has not been retried; the server explicitly advises reporting a capped request to the lead. The unrelated P5 board conflict remains untouched. At that time source, proofs, comparison and all17 gates/final fuzz were complete; publication waited for the cap/queue problem to clear. The lead subsequently reported1832 ready in mapped mode; the final validation follows below. Private logs: `boot-head1797-land.log` and `boot-head1797-land-status.log` in the artifact directory above.

## Integration onto numbered head1829

After P5's checked merge1826, the patch was moved to an independent numbered1829 checkout rather than publishing an unchecked merge with1830. All1,023 pre-existing library source files are byte-identical to that checkout; `LoadedReplay.lean` is the sole added library file. A three-way daemon merge retains all intervening peer code and changes only the import, state-only boot and explicit row-budget dispatch hunks. The1722-landing performance pair above remains a measurement against1771, not a new timing measurement against1829. Gates are being rerun against1829.

P5 has independently caught up the parent-cap test on main. Consequently the final1829 patch keeps main's `alive` helper (including zombie detection), child-cap checks, object snapshot, project HTTP200 check, follow-up workspace, no-late-write checks and uncapped retry. It adds a fresh parent journal, forbids the old exiting line and repeats all parent assertions under strict FIFO. The exact1829 parent block before this addition was:

```sh
# C27-R-parent-cap-refusal (1772): an in-process plan may finish after
# refusal, but must not stop the daemon or apply its late result.
start --land-hard-ms 150 --plan-in-process
set +e; out=$(cd C && $M land w --remote $URL 2>&1); set -e
case "$out" in *"exceeded the server's time cap"*) ;; *) fail "big landing cap reply (in-process): $out" ;; esac
sleep 1
alive || fail "the daemon stopped for an in-process planning cap"
grep -q "exceeded the time cap while being planned; refused" daemon.log || fail "no request-local parent refusal"
cmp -s log.before S/.mochi/log || fail "a capped parent wrote to the log"
cmp -s objects.before S/.mochi/objects || fail "a capped parent wrote objects"
[ "$(code "$URL/api/project")" = 200 ] || fail "the daemon did not answer after a parent cap"
(cd C && $M workspace new w4 --base head --remote $URL >/dev/null) || fail "the next request did not finish after a parent cap"
cmp -s log.before S/.mochi/log || fail "a late capped parent wrote to the log"
cmp -s objects.before S/.mochi/objects || fail "a late capped parent wrote objects"
echo "landing time cap (in-process): refused, no late effects, daemon and next request survive"
```

The integrated parent block is:

```sh
# C27-R-parent-cap-refusal: retain the default-lane assertions, then repeat
# with strict FIFO so the next request is also a completion barrier.
for ordering in default fifo; do
  set --
  if [ "$ordering" = fifo ]; then set -- --no-write-lane; fi
  : > daemon.log
  start --land-hard-ms 150 --plan-in-process "$@"
  set +e; out=$(cd C && $M land w --remote $URL 2>&1); set -e
  case "$out" in *"exceeded the server's time cap"*) ;; *) fail "big landing cap reply (in-process): $out" ;; esac
  sleep 1
  alive || fail "the daemon stopped for an in-process planning cap"
  grep -q "exceeded the time cap while being planned; refused" daemon.log || fail "no request-local parent refusal"
  if grep -q "while being planned; exiting" daemon.log; then fail "parent cap still exits the daemon"; fi
  cmp -s log.before S/.mochi/log || fail "a capped parent wrote to the log"
  cmp -s objects.before S/.mochi/objects || fail "a capped parent wrote objects"
  [ "$(code "$URL/api/project")" = 200 ] || fail "the daemon did not answer after a parent cap"
  (cd C && $M workspace new "after-parent-cap-$ordering" --base head --remote $URL >/dev/null) || fail "the next request did not finish after a parent cap"
  # Default checks progress and a finite no-write window. With --no-write-lane,
  # this accepted request cannot overtake the refused job: its original
  # computation has finished, been retired and crossed the completion gate.
  cmp -s log.before S/.mochi/log || fail "a late capped parent wrote to the log"
  cmp -s objects.before S/.mochi/objects || fail "a late capped parent wrote objects"
  echo "parent cap ($ordering): refused, survived, no late effects, daemon and next request survive"
  kill -9 $DPID; DPID=
done
```

This retains every1829 assertion with the same6000-file workload and150ms cap in the default iteration, and repeats them in FIFO. The additional follow-up cannot overtake the refused computation in FIFO, so the following byte comparisons observe its retirement. Daemon cleanup moves inside each iteration; the original uncapped landing stays after the loop. No daemon policy, budget, allowlist or skip changes. The earlier1797 exact-block/negative-control evidence is historical; the integrated final script is rerun below.

## Integration onto deployed1832

Lead reports production ready on1832 in mapped mode. Main advanced again during checkout, so this publication uses an explicit1832 numbered workspace. All1,023 pre-existing library sources match the independent1832 checkout; only `LoadedReplay.lean` is added. Three-way daemon and test merges are clean. The1832 parent-cap baseline is byte-identical to1829, and the final strengthened test is also identical, so the exact1829 old/new blocks above describe this revision too. All gates and mandatory fuzz are rerun on1832 before publication.

## Final1832 validation

All17 gates pass on the numbered1832 publication tree: every library module (including ExitsKnown), mochi/mochid/mogi/leanfacts, default build,12 standard-axiom audits, text0, TCB98entries/129files, board, four startup modes, all five default suites, all four hot suites, mapped remote, historical statements/Spec, native diagnostic and the separate direct-base comparison.

The direct1832 comparison preserves all **11,323 existing theorem statements and meanings** and **173 Spec definitions**: `statements_changed`, `spec_defs_changed`, `meaning_changed` and `approved_changed` are empty, `meaning_exact=true`, and exactly the eight LoadedReplay proofs are added. The baseline is the independently checked numbered checkout, saved before applying this patch; all1,023 pre-existing library files are byte-identical. The historical1752 comparison still has unchanged original theorem statements/Spec, but includes196 peer implementation fingerprints and12 approved changes; it is not used to claim this patch preserves meanings.

Mandatory unmodified fuzz on1832: **26passed,1existing expected text-scope failure,0unexpected failures,exit0**. It uses the nonempty256-landing Cove seed,10GB disk floor and private4GB scope. Source/config hashes remained unchanged across the gates and fuzz. The identical final parent-cap script passes loaded/hot on1832 and rejects frozen1771 at the expected parent-death assertion after its child-cap cases pass. The exact old/new blocks and no-weaker justification above apply to1832 byte for byte.

Production readiness was reported by the lead for1832 in mapped mode; published protocol4 matches this rebuilt client. This report accompanies the implementation landing from `s4p0-loaded-boot1832`. The earlier1797 refusal was not retried in a loop. All timing/peak and3,820-check `mismatches0` measurements above remain the frozen1771 pair, not new1832 benchmark measurements.
