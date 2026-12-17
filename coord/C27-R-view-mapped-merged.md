# Multi-head workspace views from the mapped reader

P7 (`codex-loaded-reads`), C27-R-view-mapped-merged. The split with P5's
C27-R-lane-deadline is published in board change 1746. P5 retains deadlines,
retries and lane scheduling. This change only alters the workspace attempt's
pure reply computation and the workspace reader planners.

A multi-head view used to construct a synthetic merge's complete `landMap`,
then check out that map. `MergedReader.reader` represents the same submit and
land with the existing `Rd2` transition closures. A snapshot is constructed
only when its key is requested. Clean file texts go straight into the existing
byte-native items. The existing bounded workspace attempt runs this reply.
Objects and log are never appended by a view; its workspace event is retained.

The reader also skips environment construction when all joined operation IDs
are already present, and when the synthetic change's own edit list is empty.
`joinShared_eq`, `applyOwnShared_eq`, `landShared_eq` and `reader_eq_shared`
are unconditional equalities. The compiler bridge is on the outer reader,
before the checkout callers compile; generated C confirms both call
`readerShared`.

A Cove-copy stack sample exposed a second cost: the raw mapped reader's
historical snapshots repeatedly decode each file's writer objects.
`MergedCached.ws` supplies P2's existing exact `SnapshotJoinMemo.reader` to
the view route, including its dense-line compiler bridge. `MergedCached.ws_eq`
and `ws_sound` reuse its equality proof under `KeyCache.Valid`. No shared
snapshot-reader implementation is changed. This wrapper remains inside P5's
bounded attempt and retirement callback.

Equal ID sets cannot justify replacing the merge by `R.head`. Canonical line
snapshots retain insertion order. `MergedReader.Counterexample` constructs two
canonical snapshots with operation orders `[1,2]` and `[2,1]`, equal ID sets,
and different snapshots. All parts are kernel checked. The reusable
`canon_ordered_unique` theorem proves uniqueness when the ordered IDs agree.
The regression also constructs a real history whose head insertion order and
frontier merge order differ, so byte equality checks this boundary.

The principal equalities are:

- `MergedReader.after_fresh`, `reader_sim`, `merge_facts`: the per-key reader
  agrees with the state obtained by the original synthetic merge.
- `readFlat_agrees`, `readLines_agrees`, `readView_agrees_main` and
  `readSides_agrees`: the transient merge's observations need reader agreement,
  without an additional whole-store invariant for that transient state.
- `readMergedCheckout_eq`: the complete checkout equals the original
  `headView`, retaining ordered files, sides, modes, marker and output.
- `MergedWire.reply_eq`, `ws_sound`: the byte reply has exactly the original
  batch, server messages and complete HTTP response. The unchanged `ws_part`,
  `planWsLazy_eq` and `planWsKey_eq` cover the ordinary planner routes too.
- `MergedCached.ws_eq`, `ws_sound`: the existing compact historical reader
  preserves the complete merged-view reply.

The assumptions are the existing successful load, `FState.Inv` and
`Rd.Agrees`. The fast branch checks that the synthetic object's hash is absent;
existing hashes keep the old collision/duplicate-object fallback. No collision
axiom, canonical-set uniqueness assumption or additional trusted cache stamp is
introduced. The cached wrapper uses the existing `KeyCache.Valid` contract.
Existing statements and `Mochi.Spec` definitions are unchanged.

`tools/view_merged_test.sh` runs the byte-level oracle for text/JSON replies,
empty main, invalid/occupied workspaces and the hash compatibility branch. It
also exercises loaded and mapped loopback daemons, two nonempty concurrent
heads, executable and symlink modes, exact checkout manifests and unchanged
objects/log. The old binary fails the mapped-reader route assertion. The
native oracle supplies empty object/log arrays to the new planner: a reload
cannot produce its matching reply.

The runtime test includes a second fixture with nonempty edits from both
authors to the same file. Both sides survive. Its actual loaded/mapped HTTP
headers and complete bodies agree in text and JSON, as do its native oracle's
batch and server messages.

The integrated gate run at source base 1764 passes all 20 checks, including
P5's actual-worker deadline regression and P3's loaded-flags regression.
The audit preserves 11,022 existing theorem statements and 173 Spec
definitions; 35 new theorems belong to this change. It reports
148 dependency-meaning fingerprint changes, no statement or Spec-definition
changes, and exact meanings. The mandatory fuzzer reports: fuzz regressions: 20 passed, 1 still failing as expected, 0 failed.
The remaining known item is C27-R-textgate-scope. TCB check: ok: 94 entries, 124 files.
The test driver is listed as unshipped, with no new trusted entry from P7.

The comparison uses locally built artifacts: source base 1745 before, and
source base 1751 plus this change after. Both clients report build 0 and protocol 4;
these are not deployed box binaries. P2's 1747 reader work and P5's 1748 deadline
work are included in the latter source base. Request timing uses a monotonic
clock around the completed CLI/RPC, including client writes and excluding
daemon boot. The RSS sampler follows children of every daemon thread and
reads child high-water RSS. Its worker-thread fork regression catches the
earlier main-thread-only sampler. Aggregate fork RSS is recorded separately
because shared pages are counted more than once.

On the private Cove copy (16,894 existing landed changes plus three genuine
branched fixture changes, two heads), the completed view writes 1,276 paths:

| Reader / artifact | Request wall | Worker peak RSS | Parent request peak RSS |
| --- | ---: | ---: | ---: |
| Before, mapped, source 1745 | 186.992 s | 6.193 GiB | 0.704 GiB |
| After, mapped, source 1751 + P7 | 28.622 s | 1.012 GiB | 0.628 GiB |
| After, loaded control | 135.749 s | 5.111 GiB | 5.348 GiB |

The measured pair is 6.53× faster, with 6.12× lower worker peak RSS. The two
checkout manifests are identical. Boot (95.202 / 72.346 s respectively) is
excluded. After's summed parent/children RSS peak is 1.610 GiB; that sum counts
fork-shared pages repeatedly and is not a physical-memory measurement. This
does not claim a worker peak below 1 GiB.

An earlier per-key implementation was interrupted after a stack sample found
repeated historical writer-object decoding. It is diagnostic evidence only;
the table uses the completed, unprofiled cached-reader run and the corrected
all-thread child sampler.

The full Cove oracle prints `mismatches 0`, comparing complete batch, server
messages and HTTP bytes in text and JSON, for both reader routes. Its test
adapter memoizes the specification reader's writer index; `oracleReader_eq`
proves it is exactly `Rd.ofState`. The first oracle run exposed repeated
index construction in that test adapter and was cancelled; the recorded RPC
timings were already complete and are unchanged. The equivalent adapter was
then rebuilt and the full oracle rerun successfully. Original source bytes
match the preserved pre-fixture prefixes, and every server objects/log pair
is unchanged.

Final validation includes native/default builds, the new regression, both
head-view modes, loaded-flags regression, fuzzer regressions, cross-project isolation, both remote
transports, retry/limits, both 60-cut crash suites, agent workflow, P5's actual
worker deadline test, text/TCB/board checks and the full statement audit.
Evidence is in `coord/C27-R-view-mapped-merged-evidence.json`.

The daemon source retains all public P5 code outside the P7 import and pure
reply branch. P5's separate first-plan FIFO policy item remains open; this
change reduces the view's computation and changes no scheduling policy.

Final integration at head 1764 retained P3's loaded-flags warmup, P6b's
refresh planner and diagnostics, and P2's mode-policy repair. A complete
backup/diff and hash/mode checks preserved all P7 files; the P7 workspace
attempt body and TCB paragraph were unchanged. The 20-check rerun validates
this combined tree. Performance provenance remains the explicitly numbered
1745 / 1751 + P7 artifacts above.
