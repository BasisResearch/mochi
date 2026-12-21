# Landing latency on the 1986 tree

## Production observation

The initial dashboard showed 15 requests with a 599 s median and a 1,237 s maximum. A separate 24-hour window ending 2026-12-21 18:15 UTC matched 16 completed landings in the service journal to land events and stored changes. The nearest-rank median was 577.016 s and the maximum was 1,237.370 s. No load was generated on the service.

| Time accounted for | Seconds across 16 requests |
|---|---:|
| planFoot, including fork and transport | 6,909.20 |
| Flat cache publication | 1,004.92 |
| Queue plus dispatch, estimated from log intervals | 841.84 |
| Before writer admission | 140.79 |
| Logged flag recovery | 58.93 |
| Remaining, including persistence and reply | 51.49 |

Planning took 76.7% of elapsed time. Fourteen requests dispatched within 72 ms. Request 167 waited about 643 s behind a writer that spent 518 s planning. Request 198 spent 1,097 s planning and about 29 ms waiting. The journal did not isolate fsync or child peak RSS. Peak observed parent RSS was 4,274 MiB. These intervals describe overlapping requests and cannot be interpreted as CPU time.

Ten landings appended a second change for modes. They accounted for 5,811 s of planning. Eight with older bases took 518–1,097 s each in planning. The two fresh ones took 178 and 207 s. Older content-only cases took 393 and 448 s and fresh ones took 57–76 s. This comparison is observational. Change 1983 landed a single JSON edit from 1967. Its companion 1984 removed four executable bits, three from paths created after 1967. Historical repair requires independent confirmation of intended modes.

## Implementation and proof boundary

* LandBase selects one line table. A verified linear suffix needs only its changed keys reread. Other histories rebuild the requested base once. LandTreeMemo.plan_sound relates the live planner to the checked reference under the existing load, state, reader and cache hypotheses. LandBase.p4_eq permits bypassing declaration reconciliation when the reader identifies that exact head as the base. ReplyTabPlan checks mode eligibility before constructing the single-object retry table.
* ModeIndex proves unconditional compiler equalities for both the mode comparison and checkout serialization. It groups tree operations once and uses first-match maps, including on duplicate keys.
* A sparse walk previously treated another writer’s modes as edits. For numbered bases on main, the mode step now requires a changed effective mode and the same live inode location in the submitted snapshot. The client includes the previous checkout modes under a reserved path excluded by the walk. A landing reply including a retry records the submitted modes beside the byte marker. This avoids guessing workspace identity from the author or advancing byte ancestry to a companion that may include other changes.
* ModeBasis proves lookup and noninterference with raw proposals and the saved modes file. ModeIntent proves exact membership in the serialized chmod object for a successful submission under its stated input and snapshot hypotheses. New executable files, links, drops and a later undo are covered. CliProof proves the additional workspace write is neutral on the store. File discovery and reading the existing mode file stay in the shell. The walk must be faithful, the workspace metadata intact and paths representable by the existing line format. A failed find aborts the request.
* An older client lacks the reserved history, so the planner falls back to the numbered snapshot. A later undo of a mode companion can be ambiguous there. A workspace last used with the old daemon may have an out-of-date modes file. Use a fresh checkout with the updated pair for validation. Legacy head markers retain their prior behavior. No deployed service or historical modes were changed.

## Measurements

Run `python3 tools/remote/perf/land-bench.py MOCHI BEFORE AFTER NEW_DIR` on private stores. Use the daemon from 1986 with only this change’s Mochid.lean timing edits for BEFORE. Both daemons use footprint, hot and two planning slots. Add `--docs-only` for a Markdown-only store or `--per-kind 1024` for 2,048 mixed files. The 512-file mixed run was independently validated. Markdown and Lean edits share a store in mixed runs. Lean edits change proof source. Separate builds check elaboration. The first request of each kind is a warmup. Fresh medians use five samples per kind and older medians use three. Mode-only edits toggle the executable bit. All pairs use the same client and seed. The client was subsequently refactored to call the proved metadata constructor and abort on find failure. A further mixed run exercises that final client against the identical measured daemon.

The table shows before → after in ms except for RSS in MiB. The JSON alongside this note includes binary hashes, per-sample rows, growth and phase timings. The wall clock includes the CLI and loopback. WAL counts time inside the store machine’s system calls. Publication includes the flat cache child and stamp. The sum of parent and direct child RSS is sampled every 2 ms, can double count shared pages and can miss short peaks.

| Store | Edit | Base | Source | Server | Wall | Plan | WAL | Publish | RSS |
|---|---|---|---|---:|---:|---:|---:|---:|---:|
| 512 mixed | content | fresh | doc | 50 → 47 | 94 → 91 | 22 → 19 | 9 → 8 | 17 → 18 | 81 → 79 |
| 512 mixed | content | fresh | lean | 72 → 68 | 116 → 111 | 38 → 36 | 10 → 11 | 20 → 19 | 86 → 85 |
| 512 mixed | content | old | doc | 96 → 87 | 140 → 131 | 58 → 45 | 10 → 9 | 26 → 29 | 84 → 86 |
| 512 mixed | content | old | lean | 113 → 100 | 156 → 144 | 73 → 61 | 9 → 9 | 29 → 29 | 85 → 93 |
| 512 mixed | mode | fresh | doc | 142 → 137 | 184 → 180 | 88 → 86 | 11 → 11 | 30 → 29 | 100 → 98 |
| 512 mixed | mode | fresh | lean | 138 → 138 | 180 → 181 | 88 → 87 | 9 → 12 | 30 → 30 | 101 → 97 |
| 512 mixed | mode | old | doc | 229 → 174 | 273 → 221 | 167 → 106 | 8 → 8 | 38 → 42 | 110 → 107 |
| 512 mixed | mode | old | lean | 222 → 161 | 266 → 205 | 162 → 101 | 8 → 8 | 39 → 38 | 110 → 104 |
| 512 docs | content | fresh | doc | 47 → 46 | 85 → 85 | 20 → 18 | 8 → 8 | 16 → 18 | 81 → 82 |
| 512 docs | content | fresh | guides | 53 → 49 | 91 → 87 | 20 → 18 | 11 → 11 | 18 → 18 | 81 → 83 |
| 512 docs | content | old | doc | 85 → 76 | 123 → 114 | 46 → 37 | 7 → 8 | 28 → 29 | 84 → 86 |
| 512 docs | content | old | guides | 84 → 79 | 122 → 118 | 45 → 38 | 8 → 9 | 27 → 28 | 84 → 88 |
| 512 docs | mode | fresh | doc | 128 → 125 | 166 → 163 | 78 → 77 | 12 → 10 | 30 → 30 | 100 → 101 |
| 512 docs | mode | fresh | guides | 127 → 127 | 165 → 165 | 78 → 76 | 11 → 11 | 31 → 30 | 100 → 100 |
| 512 docs | mode | old | doc | 209 → 152 | 248 → 190 | 145 → 86 | 8 → 8 | 39 → 40 | 107 → 102 |
| 512 docs | mode | old | guides | 201 → 151 | 240 → 190 | 139 → 87 | 9 → 9 | 39 → 41 | 107 → 103 |
| 2048 mixed | content | fresh | doc | 230 → 227 | 314 → 324 | 193 → 177 | 9 → 8 | 22 → 22 | 226 → 227 |
| 2048 mixed | content | fresh | lean | 316 → 322 | 398 → 421 | 265 → 271 | 19 → 11 | 22 → 22 | 250 → 252 |
| 2048 mixed | content | old | doc | 592 → 385 | 742 → 479 | 443 → 300 | 8 → 8 | 75 → 66 | 236 → 238 |
| 2048 mixed | content | old | lean | 588 → 460 | 689 → 561 | 500 → 379 | 8 → 8 | 72 → 66 | 261 → 263 |
| 2048 mixed | mode | fresh | doc | 744 → 708 | 828 → 792 | 610 → 572 | 17 → 16 | 86 → 87 | 278 → 269 |
| 2048 mixed | mode | fresh | lean | 748 → 703 | 833 → 786 | 607 → 566 | 20 → 16 | 88 → 88 | 278 → 269 |
| 2048 mixed | mode | old | doc | 1151 → 862 | 1233 → 954 | 958 → 666 | 9 → 9 | 112 → 114 | 286 → 287 |
| 2048 mixed | mode | old | lean | 1103 → 842 | 1185 → 928 | 920 → 658 | 9 → 9 | 106 → 110 | 286 → 277 |
| 512 final | content | fresh | doc | 49 → 47 | 92 → 91 | 21 → 19 | 7 → 7 | 17 → 17 | 78 → 80 |
| 512 final | content | fresh | lean | 74 → 68 | 117 → 112 | 38 → 36 | 14 → 11 | 19 → 18 | 87 → 88 |
| 512 final | content | old | doc | 96 → 82 | 140 → 126 | 57 → 44 | 8 → 9 | 28 → 27 | 83 → 85 |
| 512 final | content | old | lean | 113 → 100 | 156 → 143 | 72 → 61 | 8 → 9 | 28 → 27 | 88 → 92 |
| 512 final | mode | fresh | doc | 137 → 136 | 180 → 179 | 88 → 86 | 11 → 10 | 29 → 29 | 99 → 96 |
| 512 final | mode | fresh | lean | 139 → 139 | 183 → 184 | 88 → 86 | 12 → 12 | 29 → 31 | 99 → 97 |
| 512 final | mode | old | doc | 232 → 164 | 275 → 208 | 167 → 102 | 8 → 8 | 41 → 38 | 106 → 99 |
| 512 final | mode | old | lean | 261 → 161 | 306 → 204 | 189 → 102 | 8 → 8 | 39 → 37 | 106 → 99 |

Serial queue medians were 0–1 ms. A single concurrent disjoint pair exercises queueing. Writer order can switch, so those timings are descriptive. In the independent 512-file mixed run the second request waited 79 → 62 ms. Peak summed RSS was 98.42 → 97.98 MiB for content and 111.28 → 108.05 MiB for modes. The older Lean content median grew from 85.38 to 93.41 MiB. The larger run showed a small fresh Lean slowdown. These short runs do not establish a production speedup or a memory reduction. Genuine two-object edits still use the expensive fallback. Flat publication remains a material serial cost.

## Gates

The full module build and both executables passed. The exact tree comparison against 1986 checked 11,487 theorem statements and 173 specification definitions, with zero changes or exceptions. The implementation changed dependency fingerprints for 792 theorems. Lean.collectAxioms checked those and all 38 additions against propext, Classical.choice and Quot.sound. The trusted file manifest check passed. Execution timings, process memory and filesystem effects are empirical.

Mochi-only tests covered the agent workflow, conflicted tables, mode edits, P4 retry, loaded and footprint snapshots, local and remote parity, protocol refusals and a private daemon restart. The original remote test expected obsolete retry advice. It now checks for the warning to verify the outcome first. The short-body fixture uses an explicit socket half-close on macOS. The export opt-out covers the remaining conflicted export fixture too. The new stale-workspace test checks concurrent mode changes, later additions, links, renames, explicit edits, undo and failed discovery on loaded, mapped and loopback footprint routes. The continuation test covers author changes, explicit checkouts and intervening content edits. No mirror export was run.
