# C31-G7: validate boot cache proposals before use

The 1014 boot shell checked lengths, covered-prefix and payload hashes,
checksum framing, table headers and bounds. Those checks did not establish
that a semantically wrong but well-formed cache held canonical rows, or that a
covered prefix was healthy. The conditional `locsIxMemo_eq` and
`textIndexMemo_eq` statements alone therefore did not justify every runtime
cache hit. Their statements are unchanged.

`footprintIndex` now constructs a proposal without publishing it, computes the
original full `locsIx ob lb`, and passes both to `Disk.checkedMemo`. The selected
pair equals the full builder on every input. A rejected proposal is replaced
with the canonical result. The original early guards still avoid interpreting
obviously missing, stale, torn or damaged caches.

`prepareFootTexts` likewise constructs a proposed text table without publishing
it, then runs the original streaming builder. Only one object's decoded rows
are live at a time. The complete proposed bytes are compared with the complete
canonical stream; every boot derives the count, sorted flag and previous ID
from that stream. A resealed wrong fold state cannot become the next stamp.
No proposal reaches the mapped reader before this check. A failed bounded
stream build keeps the existing no-text-table reader fallback.

`checkedMemo_eq` proves that selection equals its canonical argument for any
candidate, with no axioms. `checkedMemo_hit` proves that an accepted proposal
is exactly canonical, also with no axioms. `checkedLocsIx_eq` and
`checkedTextIndex_eq` specialize selection to the old full builders using only
`propext`, `Classical.choice`, and `Quot.sound`. None has a cache-provenance,
healthy-prefix, unchanged-index, append-order, or collision-freedom premise.
The original canonical builders, faithful filesystem operations, and existing
mapped-reader/store contracts remain the boundary. The separate pre-existing
writer-table stamp is unchanged.

This deliberately repeats the expensive builders during warm validation. The
memo-only timings reported for 1014 no longer describe this checked path. A
cheaper validator needs an additional proved construction; hashes alone do not
supply one. P6's publish-and-listen code is untouched: the only Mochid function
bodies changed are `footprintIndex` and `prepareFootTexts`.

Gates, against the exact official head-1021 source dictionary:

- Native build 1,136 jobs and default build 527 jobs pass.
- 8,361 existing theorem statements and 173 spec definitions are unchanged;
  `meaning_exact: true`, with no changed meanings or approval exceptions.
- `no_sorry_text: 0`; TCB check 80 entries / 98 files, with no entries added.
- Remote, retry, crash, and limits suites pass in both loaded and mapped modes.
- `foot_reuse_test.sh`: `mismatches 0`. Missing caches, all four independently
  damaged cache files, interrupted publication, store rewind/regrowth, and
  byte-exact forge replies and table files are covered. Additional tests alter
  locator, change-index and text offsets and recompute valid metadata checksums
  and framing: all three proposals are rejected and canonical bytes restored.
  A separately resealed forged text fold state is repaired exactly.

The copy comparison runs only private reflink stores. The production reply case is
the first 64 complete frames (32 landings) of retained production prefix 794,
with its entire original objects file, not the current live head; successful
full clone and current-prefix pulls are independently decoded against the
entire seed, and divergent-prefix refusal is compared byte for byte. Both
versions use the same in-process reply mode to avoid the previously observed
forked reply transport timeout. Cove probes use the usual child mode. Raw
results and the final cost are recorded in the companion evidence JSON.


The full prefix-794 head-1021 baseline did not reach readiness within its
900-second deadline. It completed table/text preparation, reported
`main=794 headIs=none opCache=1531133`, then waited in the pre-existing
publication window. The runner stopped and reaped its own daemon; source-store
hashes were unchanged. Host load rose from about 8 to 120 during this attempt.
No corrected-code attempt was started in that failed paired run. This remains
an unpassed full-copy startup case; it is not represented as a passing gate or
a measurement of the cache correction. The smaller prefix and full Cove runs
isolate the completed validation without modifying P6's publication path.

Reproduce the successful byte comparison after the paired `run.py` invocations
with `python3 -B tools/diag/c31-boot-reuse/check-checked.py /tmp/boot-checked`.
The runner also records parent CPU seconds and launch/ready load averages so
shared-host wall times are not mistaken for a controlled production estimate.


| Copy, one warm sample per binary | Unchecked / checked wall | Unchecked / checked CPU | Unchecked / checked peak |
| --- | ---: | ---: | ---: |
| Production log prefix32, full original objects | 92.5 / 102.7 s | 87.0 / 95.3 s | 380 / 350 MiB |
| Full Cove, 16,894 changes | 136.2 / 189.0 s | 129.7 / 173.4 s | 814 / 819 MiB |

These are observed shared-host samples, not a controlled latency estimate. Cove
remains below 1 GB: checked HWM 838,792 KiB = 858,923,008 bytes. The validation
cost is substantial and deliberately accepted for safety; the previous 1014
memo-only speedup is withdrawn for this checked boot path.

**Comparisons: mismatches 0.** Both full canonical table files match in both
pairs; complete production-prefix response headers and bodies match. Successful
clone bytes are 126,752,193; current-prefix pull 1,733; divergent-prefix typed
refusal 101. All use HTTP 200. Authoritative objects/log hashes are unchanged.
Both corrected runs exercised and passed both exact canonical comparisons.

Evidence: [machine-readable results](C31-G7-boot-cache-checks-evidence.json).
Corrected binary: `spec/.lake/build/bin/mochid`, SHA-256
`8ef5789fccbdef32853e6f2a68f6e820223a53d29b9edb4547a0cf537cdc44c1`.
Exact baseline1021 binary SHA-256:
`c596ce2c14813892e33b476515b99537ae6f3af6e9f150659b10b1e058cdafa9`.
Raw gate logs and private run directories use `/tmp/boot-checked-*`; the landed
JSON retains the paired metrics, hashes, phases, gate report and failed full-copy
baseline rather than depending on temporary paths alone.

Patch audit: the client excludes `__pycache__` from its workspace walk, so this
landing also removes the already tracked generated
`tools/__pycache__/no_sorry_text.cpython-314.pyc`. Restoring its identical bytes
does not change that client behavior; its Python source is unchanged.


## Recheck after stale import flag L1027

Change 1027 landed without tree conflicts, but read an older DeclSkipVerts
module while P2's 1026 added its DeclMarks import. Refresh reached head1030
without conflicts and preserved P6's CompactOnce import and publication code.
Both cache proof modules and both cache I/O function bodies are byte-identical
to the copy-tested correction. Source fingerprints are in the evidence JSON.

The merged native build (1,140 jobs), default build, statement check (8,361
existing theorems / 173 spec definitions, exact meanings), no-sorry text (0),
TCB (80/98), corruption suite, and remote/retry/crash/limits suites in both
modes all pass again. The merged binary replays both successful copy cases:
complete tables, production-prefix reply bytes and headers, independently
decoded successful replies, and authoritative store hashes still match:
**mismatches 0**.

Merged head1030 with both peers' changes: Cove boot **68.9 s**, parent CPU
68.6 s, peak **852,552 KiB = 873,013,248 bytes (833 MiB)**; production prefix32
boot 43.2 s, CPU 43.1 s, peak 388,572 KiB. These are integration replays, not
an isolated measurement of P5's validation cost: P6's optimization and the
host load also changed. Both remain checked builds that run the full original
builders to validate proposals. The earlier full-prefix794 head1021 baseline
startup failure remains explicitly recorded; it was not retried as part of
this post-refresh integration replay.

Exact merged tested binary: `spec/.lake/build/bin/mochid`, SHA-256
`9a8d1899c9153546c81ac73af4e00065a23171f2d2bfecd43264a2318a022ceb`.
The initial8ef artifact is frozen at `/tmp/boot-checked-tested-bin/mochid`.
The comparison script's `--merged` option reproduces the complete integration
file/response comparison as well as the original pairs.


Final stale-import review: resolve1034 closed L1027 but itself read the older
ReplanReplyFast before peer1033 added OwnSparse. A fresh official head1035
workspace carried zero edits/removals, and its no-op refresh was clean. Its
entire Mochid source and both cache proof modules match the fully tested1030
bytes. The only additional Lean changes are OwnSparse, its ReplanReplyFast
import, and a nonshipped profiling driver. OwnSparse and ReplanReplyFast kernel
checks pass (275 jobs); the new equivalence and existing reply proofs depend
only on the standard three axioms. No cache/boot implementation changed, so
the fully repeated1030 runtime and copy gates remain the cache evidence. This
review acknowledges the concurrent planning-only update; it does not claim a
new full-copy startup measurement. The exact merged copy-tested9a8 artifact is
also frozen at `/tmp/boot-checked-merged-tested-bin/mochid`.
