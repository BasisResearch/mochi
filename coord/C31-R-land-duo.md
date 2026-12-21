# Two-object landing from current and older bases

On a private 2,048-file store, an edit to both Markdown and Lean with executable bit changes took 682 → 367.5 ms at head and 965 → 602 ms two changes behind. Peak sampled parent plus child RSS for these runs, including the concurrent pair, was 315.2 → 267.6 MiB. These are MBP results. There was no production replay or deployment.

## Measured changes

The baseline is canonical change 1989, with the same spec sources as 1988. Each arm uses the same baseline client, seed objects and log. Each store has equal numbers of Markdown and Lean files. The mixed request edits one file of each kind and changes both modes in one companion. Every two-object trial checks the second receipt. Lean edits change proof source. Elaboration is outside the timer.

Run `python3 tools/remote/perf/land-bench.py MOCHI BASELINE CANDIDATE NEW_DIR --combined --mixed` with GNU chmod on PATH. Add `--per-kind 1024` for the larger store. Repeat in another directory with daemon arguments reversed. Both daemons run with `--footprint --hot --plan-pool 2` on loopback. The table pools both orders after one warmup per source in each order. Medians have ten fresh and six older observations per cell. Wall includes the client. Plan includes child transport. WAL covers the measured store calls. Times are ms. RSS is MiB.

| Files | Base | Source | Server | Wall | Plan | Publish | WAL | RSS |
|---:|---|---|---:|---:|---:|---:|---:|---:|
| 512 | fresh | Markdown | 129.5 → 69 | 173.3 → 113.2 | 91 → 31 | 19.5 → 20 | 9.5 → 11 | 99.4 → 86.4 |
| 512 | fresh | Lean | 131 → 87.5 | 174.5 → 131.1 | 90.5 → 47.5 | 19.5 → 20 | 9.5 → 11 | 98.8 → 90.6 |
| 512 | fresh | both | 131.5 → 85.5 | 175.6 → 133.4 | 91 → 47 | 20.5 → 20 | 9 → 10.5 | 99.8 → 90.5 |
| 512 | old | Markdown | 197.5 → 135 | 241.6 → 179.2 | 113 → 85 | 56.5 → 25 | 9 → 7.5 | 105.6 → 92.5 |
| 512 | old | Lean | 193.5 → 145 | 237.5 → 189.1 | 114 → 97.5 | 52 → 23.5 | 8.5 → 8 | 105.3 → 97.1 |
| 512 | old | both | 193.5 → 142.5 | 237.6 → 188.1 | 112.5 → 94.5 | 52 → 24.5 | 8.5 → 9 | 106.4 → 96.5 |
| 2048 | fresh | Markdown | 670.5 → 289.5 | 752.2 → 373.3 | 583.5 → 207 | 31 → 33 | 16 → 15 | 274.3 → 238.7 |
| 2048 | fresh | Lean | 678 → 359.5 | 761.7 → 442.1 | 594.5 → 283 | 31.5 → 32.5 | 14.5 → 12.5 | 275.4 → 251.5 |
| 2048 | fresh | both | 682 → 367.5 | 765.2 → 451.1 | 598 → 286 | 32 → 34.5 | 15.5 → 16 | 275 → 250.8 |
| 2048 | old | Markdown | 962.5 → 549 | 1045.6 → 631.7 | 700 → 422.5 | 173.5 → 45.5 | 9 → 9 | 288.1 → 234 |
| 2048 | old | Lean | 963 → 618 | 1046.4 → 702 | 708.5 → 493 | 161.5 → 46.5 | 9 → 9.5 | 289.2 → 244.2 |
| 2048 | old | both | 965 → 602 | 1048.7 → 689.5 | 718 → 478.5 | 152 → 45.5 | 9 → 9 | 291.8 → 244.3 |

The 512-file mode-only run used the same harness without the two switches. Fresh Markdown and Lean server medians were 127 → 64 and 124 → 65 ms. Older medians were 165 → 108 and 164 → 102 ms. There were five fresh and three older samples per kind.

Content-only controls used one object. At 2,048 files, fresh Markdown, Lean and mixed server medians were 191 → 182, 267.5 → 260 and 277.5 → 275 ms. Older medians were 438 → 431, 506 → 498.5 and **506.5 → 511 ms**. That last wall median grew from 590.5 to 602.9 ms. Its server direction reversed between orders. Fresh two-object publication also rose by 1–2.5 ms at this size. No general content-only gain is claimed.

| Two-object workload | Peak parent | Peak children | Peak simultaneous sum |
|---|---:|---:|---:|
| 512 combined | 80.4 → 73.5 | 33.1 → 27.6 | 113.4 → 98.7 |
| 2,048 combined | 157.9 → 134.9 | 162.6 → 132.6 | 315.2 → 267.6 |
| 512 modes only | 80.5 → 74.8 | 30.5 → 22.2 | 110.6 → 96.5 |

The largest simultaneous sum includes all trials, warmups and pairs. Parent and child maxima need not coincide. Sampling every 2 ms can miss peaks and counts shared pages more than once. At 2,048 files the two orders gave peak sums of 315.22 → 250.45 and 297.45 → 267.55 MiB. Across all workloads at that size the peak was 315.22 → 267.55 MiB. Content-only child peaks were flat at 127.3 MiB.

The adjacent [evidence](C31-R-land-duo-evidence.json) includes hashes and all 544 request rows. Each run lists the baseline and candidate explicitly. One 512-file candidate content warmup had no child sample. The two rows of each concurrent pair share memory and growth measurements. Writers start from one base, change disjoint paths and must receive adjacent nonoverlapping batches in either order. The second two-object writer waited 859 → 542 and 862 → 425 ms at 2,048 files. Pair timings are descriptive. Serial receipts and store growth matched. Every arm checked a restart against file hashes and executable bits.

## What Lean checks

* `Duo.nativePlan_sound` and `LandTreeMemo.plan_sound` identify the complete result with the guarded loaded planner under the existing snapshot relation, invariant, key cache and line table hypotheses. Both the content append and chmod use the same preview. The mode object depends on the whole frontier after content. The retry check uses the content ID after both appends. The proof covers replay, replies and the batch. A declined certificate still calls the compatibility planner. No claim that every request takes the fast path.
* `ForkRows.check_eq` shows that the line snapshot of an untouched file is unchanged across a checked fork. The suffix starts from one base. Each later node has at least one parent and every parent has already been covered. Equal line snapshots join idempotently. Any writer on either branch, or a missing positive row, requires a destination read. Paths come from the destination. With canonical prior rows and the existing load, invariant, reader and cache hypotheses, `advance_eq` and `produce_eq` prove equality to the previous producer and its encoded packet. Both child and fallback use the new producer.
* `LandAdmission.frontier_eq` uses the existing valid key cache. `admission_eq` uses the runtime equality between packed and expanded keys. On a cold early tree check, `cold_eq` identifies paths, ordering and the size gate with the uncached basis computation. The bounded child computes line lengths without joining file contents. The parent no longer populates the status cache on this miss.
* A lost reply followed by restart on 1989 could make added and renamed paths look like duplicate creations. `LandAdmission.no_retry` excludes both retry predicates when there is no matching agent, intent and dependency list. On a potential match the early check defers to the ordinary planner. The metadata match alone authorizes nothing. The original importer premise of the early clash check remains. The delay before writer admission, process limits, cache provenance, actual file operations, scheduling and memory use remain empirical or part of the existing shell boundary. No C, format, durability protocol, trusted manifest or acknowledgment order changes.

## Checks

The complete module and executable build passed on Lean 4.34.1. The tree comparison against 1989 kept all 11,530 previous theorem statements and 173 specification definitions with zero exceptions. Dependency fingerprints changed for 30 theorems. `Lean.collectAxioms` found only propext, Classical.choice and Quot.sound across those and all 31 new theorems. The trusted file manifest passed.

* `lake env lean --run DuoCheck.lean` in spec passed 18 cases. It constructs the fast answer, checks admission, compares the batch and encoded server and reply actions against live and reference plans, and replays the result. Cases include cold caches, older bases, multiple chmods, links, legacy inputs, concurrent modes, undo and a blocked companion hash. The old native planner declines the pairs. Checked forks have positive and incomplete-suffix witnesses. Substituting the prior producer fails the route check.
* Flat publication passed ten cases including cold reconstruction from objects and log, warm restart, damage and offline append. Lost-reply retries restored the mode file and content marker with unchanged durable bytes. Thirteen nonlinear boot checkouts matched. The reuse suite passed cache damage and regrowth comparisons with its Linux-only /proc timing assertion omitted on macOS. The early duplicate test ran with its platform skip lifted. A new collision was refused before planning and a disjoint older submission landed.
* Modes, stale workspaces, continuation, conflicted bases, P4 retry, loaded and mapped overlap handling, the agent workflow, compact basis cap refusal and remote parity passed. The remote suite matched 43 commands and 49 GET/CLI comparisons. Export fixtures were disabled. A private daemon crash test retained 36 acknowledged edits exactly once through four kills and three quiet-point replay checks.
* `tools/remote/status_basis_test.py:163` still expects success for a conflicted numbered base. Baseline and candidate both returned HTTP 409 for change 5 with identical diagnostics. Tracked separately in `C31-R-conflicted-status-test`. The server status policy and fixture are unchanged.
