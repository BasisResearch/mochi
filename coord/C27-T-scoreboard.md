# C27-T — Cove dogfooding scoreboard

Update 2026-12-13: [build 782 measurements](C27-T-scoreboard-782.md) use
the **exact published client** and an unmodified published-source daemon rebuilt
locally. Production Cove currently serves an **empty store**: clone and its
subsequent pull succeed at 14.82 and
15.37 MiB client peak, while pulling the
populated fixture correctly refuses the non-prefix history (no HTTP 413,
674.15 MiB). Those successes do not certify a
populated production transfer. On the full private Cove copy, clone, no-op pull
and one-change pull all succeed with **mismatches 0**:

| Operation | Wall s | Client peak MiB | Result |
| --- | ---: | ---: | --- |
| clone | 24.346559 | 883.89 | success |
| pull-clean | 30.845952 | 675.55 | success |
| pull | 50.607848 | 773.68 | success |

The five requested 782 pairs still lose every wall-time comparison:

Wall is the median completed subprocess time; RSS is the maximum kernel peak across samples. MiB = 2²⁰ bytes. Ratios are Mochi/Git; values above 1 lose. For mixed outcomes, wall and ratios use successful samples and failed counts stay visible. RSS includes all attempts. Daemon tree RSS is a sampled sum and double-counts shared fork pages.

| Operation | n M/G | Mochi wall s | Git wall s | Time × | Client RSS MiB M/G | RSS × | Daemon tree MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| show | 1/1 | 2.497859 | 0.003663 | 681.87 | 76.34/6.70 | 11.40 | 4368.60 |
| land | 1/1 | 13.985605 | 0.115676 | 120.90 | 95.95/10.16 | 9.44 | 9389.40 |
| refresh | 1/1 | 31.221263 | 0.038527 | 810.37 | 95.84/12.83 | 7.47 | 11716.86 |
| resolve | 1/1 | 46.536887 | 0.043889 | 1060.32 | 95.98/11.46 | 8.38 | 10480.09 |
| conflicts | 1/1 | 21.954959 | 0.003955 | 5551.24 | 14.00/5.91 | 2.37 | 9639.77 |

Operations where Mochi loses (equality also fails the strict bar):

- show: time 681.87×, client RSS 11.40×
- land: time 120.90×, client RSS 9.44×
- refresh: time 810.37×, client RSS 7.47×
- resolve: time 1060.32×, client RSS 8.38×
- conflicts: time 5551.24×, client RSS 2.37×

The five-row daemon individual-process kernel peak is **7,332,812 KiB**,
above the 1,000,000,000-byte limit. The opt-in footprint daemon was not selected.
Exact artifacts, production replies, all commands, checks and setup latencies
are in [782 raw results](C27-T-scoreboard-782-results.json). The
[759 follow-up](C27-T-scoreboard-759.md) and
[proved 781 client correction](C27-T-client-pull.md) remain available.
The remaining table is the original **731 baseline**, retaining its original
failures and measurements:

**The bar is not met.** Published build **731** loses the wall-time comparison
on every completed requested operation; pull fails HTTP 413. The daemon's largest
observed individual-process kernel peak is **13.83 GiB** (14,502,164 KiB), above
Kiran's **1,000,000,000-byte** limit. Its resident size at readiness is about
4.6 GiB. Full clone also peaks at **28.25 GiB in the client**.

Measured 2026-12-13, 10:23–10:39 UTC, on Vibux: AMD Ryzen AI 9 HX 370,
NixOS x86-64, Git 2.54.0, Lean 4.34.1
(`5045d0056413266e57c625dcd7c365b10e377c52`), GCC 15.3.0. These are real CLI
requests to a private loopback `mochid serve --hot`, with a kept flags table
and default limits. Heavy work ran serially under the fleet's heavy-test lock,
at nice 10. No production mutations, GitHub pushes, cache dropping, or unrelated
process control occurred. This is a shared host, not a dedicated benchmark rig.

The provided Cove production-copy fixture contains **16,894 changes**,
291,350,845 store bytes and 1,271 file blobs. Every initial blob hash matches
Git head `ae6b514e3271286b2c09664dd916b2989c02adf4`
(`kiranandcode/cove`, branch `cove`). Git has 16,894 first-parent commits and
19,062 total DAG commits; the Mochi import contains the first-parent history.
Both systems start from that pinned content, then receive corresponding controlled
edits. Original fixture objects/log hashes remain unchanged.

Two provenance limits remain explicit. The public Cove forge API returned
`{"changes":[]}` at 09:00 UTC, so the provided fixture's identity as the **current
live server head could not be certified**. Also, the exact production daemon ELF
is unavailable (existing board item C27-T-K-R2). This run uses the **unmodified
published 731 source rebuilt on the measuring host**, not a retrieved box ELF.
`/dl/v3/head` reported 731 before and after this run. Published source SHA256:
`90d327a252c6e572b5187ed861d05114208b105952608d489d6eaa3347f09f37`.
Both measured binary hashes, command arguments and fixture hashes are in the
[saved results](C27-T-scoreboard-results.json). These are same-host loopback
measurements, not production-network latency or an exact-box certification.

Deployment 745 was observed at 11:07 UTC, after the run and during publication.
The table remains pinned to measured build 731; it does not measure 745.

<!-- BEGIN GENERATED SCOREBOARD -->
Wall is the median completed subprocess time; RSS is the maximum kernel peak across samples. MiB = 2²⁰ bytes. Ratios are Mochi/Git; values above 1 lose. For mixed outcomes, wall and ratios use successful samples and failed counts stay visible. RSS includes all attempts. Daemon tree RSS is a sampled sum and double-counts shared fork pages.

| Operation | n M/G | Mochi wall s | Git wall s | Time × | Client RSS MiB M/G | RSS × | Daemon tree MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| clone | 1/1 | 250.457285 | 2.183570 | 114.70 | 28927.26/206.53 | 140.06 | 5506.69 |
| clone-head | 1/1 | 0.367159 | 0.326575 | 1.12 | 34.56/50.20 | 0.69 | 5089.46 |
| pull | 1/1 | 100.912264 **FAILED** | 0.024484 | failed/unpaired | 20023.10/14.54 | 1377.56 | 5094.61 |
| pull-clean | 1/1 | 109.357295 **FAILED** | 0.013525 | failed/unpaired | 20023.29/8.34 | 2402.04 | 5229.69 |
| status | 1/1 | 8.841657 | 0.111281 | 79.45 | 72.43/9.88 | 7.33 | 11387.25 |
| log | 1/1 | 1.259633 | 0.002567 | 490.78 | 137.34/7.34 | 18.71 | 4707.49 |
| show | 1/1 | 2.865196 | 0.003576 | 801.12 | 92.70/6.75 | 13.73 | 4703.67 |
| blame | 1/1 | 1.251056 | 0.504786 | 2.48 | 43.73/129.43 | 0.34 | 4711.43 |
| workspace-new | 1/1 | 6.730611 | 0.097314 | 69.16 | 102.03/37.06 | 2.75 | 4789.20 |
| land | 1/1 | 14.362816 | 0.041198 | 348.63 | 96.54/10.11 | 9.55 | 10666.18 |
| refresh | 1/1 | 34.985611 | 0.041653 | 839.92 | 96.35/12.89 | 7.48 | 12979.14 |
| resolve | 1/1 | 74.481128 | 0.032711 | 2276.94 | 96.61/11.82 | 8.18 | 11343.89 |
| conflicts | 1/1 | 24.123004 | 0.003278 | 7359.68 | 14.43/5.79 | 2.49 | 10964.59 |
| conflicts-clean | 1/1 | 13.647230 | 0.003313 | 4119.25 | 12.59/5.13 | 2.45 | 10106.94 |

Operations where Mochi loses (equality also fails the strict bar):

- clone: time 114.70×, client RSS 140.06×
- clone-head: time 1.12×
- pull: incomplete/failed (Mochi exit 1 after 100.912264s); no successful time ratio
- pull-clean: incomplete/failed (Mochi exit 1 after 109.357295s); no successful time ratio
- status: time 79.45×, client RSS 7.33×
- log: time 490.78×, client RSS 18.71×
- show: time 801.12×, client RSS 13.73×
- blame: time 2.48×
- workspace-new: time 69.16×, client RSS 2.75×
- land: time 348.63×, client RSS 9.55×
- refresh: time 839.92×, client RSS 7.48×
- resolve: time 2276.94×, client RSS 8.18×
- conflicts: time 7359.68×, client RSS 2.49×
- conflicts-clean: time 4119.25×, client RSS 2.45×

<!-- END GENERATED SCOREBOARD -->

The primary clone comparison is full history without checkout versus Git bare
clone over `file:// --no-local`. Head-only clone with checkout versus Git shallow
clone is an additional row. Pull updates the store versus Git fetch; refresh
updates a checkout while preserving a disjoint local edit versus
`git pull --rebase` with a corresponding local commit. Status is
`workspace status`; log is the latest 20 entries; show and blame use
`kitty/screen.c`; workspace creation compares with detached `git worktree add`.
Land and resolve compare with **stage + commit + push**, with all those Git
steps inside the timer. Land adds a small file; resolve chooses content for a
real same-line conflict. Git's unmerged index and Mochi's durable flags have
different semantics; this mapping measures the corresponding user actions.
The [harness protocol](../tools/diag/c27-scoreboard/README.md) gives exact commands.

Wall time uses `perf_counter_ns` around an executed subprocess and a **blocking
wait for its exit**, with stdout written to regular files. Result checks force
and verify the work; no Lean `tm` timing is used. GNU time records kernel client
peak RSS, including foreground descendants by maximum process peak. The current
suite has one sample per case; the printed ratios describe this run, with no
precision or regression claim from a single shared-host sample. The 12% head-only
clone gap especially needs repetition for a reliable ranking.

The daemon column is a 10 ms sampled sum of the owned process tree's RSS.
Fork-shared pages are counted more than once, and short peaks may be missed.
The 1 GB failure uses an **individual-process kernel VmHWM**, independent of
that summation. Daemon and client memory are separate quantities. Boot took
86.87 s and is excluded from command latency. One-off flags preparation, reused
from the first run, took 346.40 s and peaked at 9,915,656 KiB; it is separate setup.
An isolated footprint planner below 1 GB does not establish the full service bound.

The functional gaps also block dogfooding:

- **Pull fails with default intake limits.** The no-op attempt took
  109.357295 s and 20,503,844 KiB client RSS; the one-change attempt took
  100.912264 s and 20,503,656 KiB. Both exited 1 with HTTP 413. The client's
  entire 929,554-byte local log exceeds `Limits.readBody = 65536` on
  `POST /api/v1/read`; clone's empty log passes. These are costs to failure,
  with no successful time ratio. Postflight hashing confirms both failed pulls
  left their full-clone receiver equal to the initial input.
- **Read-after-land visibility lags.** The first conflicts probe after the
  conflicting landing returned "nothing to resolve" in 11.939711 s, then a
  second probe exposed the open flags. Establishing visible open items took
  35.787210 s outside the timed conflicts call. After resolve acknowledged success
  in 74.481128 s, the first closure probe still saw open flags; closure was
  confirmed after 49.975204 s of additional probing. These probes, replies and
  journals are saved. CLI timings stop at acknowledgment, not at observed read
  visibility; the table does not hide a stale reply as a fast conflicts success.
- **Filesystem fidelity differs.** All blob bytes match, but there are 69 mode
  mismatches: 68 executable files, including `dev.sh`, become non-executable;
  `terminfo/78`, a Git symlink to `x`, becomes a regular one-byte file. Symlink
  blob comparisons use link-target bytes. Byte equality does not establish
  equivalent checkouts.
- **The mirror workflow is unavailable.** A real `mochi mirror` sync on the
  731 copy returned 404, as did the earlier light production mirror-log probe.
  The published client bundle lacks an adjacent `mread`. The harness retains
  this failure and uses the measured remote CLI reads; standalone reader timings
  are not substituted for an installed workflow.

All successful show/clone/workspace results, preserved refresh edits and chosen
resolution content were checked. Log entry counts and blame source lines were
checked. A real same-line conflict was created in both systems and verified closed
after resolution. Pull failures remain failures; no successful pull equality is
claimed. All owned daemon process groups were stopped. The
[saved JSON](C27-T-scoreboard-results.json) contains 48 commands, raw timings,
outputs for failed/visibility cases, journals, identities, boot and memory data.

The [704 baseline](C27-T-scoreboard-704.md) and its
[100-command raw data](C27-T-scoreboard-results-704.json) are retained separately.
Deployment 731 interrupted the initial publication, so this full suite was rerun
on 731 rather than mixing builds. Refresh was 192.64 s on 704 and 34.99 s on
731; those observations are useful directionally, not a controlled regression
experiment with matched cache state. The current ratios all use 731 and its
paired Git samples.

Reproduce the table without temporary stores:

```sh
python3 tools/diag/c27-scoreboard/report.py coord/C27-T-scoreboard-results.json
```

Validation: Ruff check/format clean; five pytest regressions pass against both
builds; the unmodified published 731 `nice lake build mochi mochid mmapcheck`
passes 794 jobs with six threads; `tools/no_sorry_text.py` reports 0.
No Lean definitions, theorem statements, axioms or trusted runtime code changed.
The harness checks include real tiny-fixture workflows, failed commands never
counting as wins, mixed outcomes, saved-JSON rendering and symlink blob fidelity.

Board record: C27-T-scoreboard and five concrete follow-ups are in
[`C27-T-scoreboard-worker.json`](C27-T-scoreboard-worker.json) and the canonical
board. The harness and results landed in 742. Gates merged the 732/741/742 board
sides in 746, retaining all 217 records and the peer updates; L742 is closed.
Follow-ups cover pull intake, mirrors, visibility, modes and live-head provenance;
the existing C27-T-K-R2 tracks the exact box artifact.
