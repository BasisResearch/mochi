# C27-T — build704 baseline

Measured before deployment731; the current scoreboard is [C27-T-scoreboard.md](C27-T-scoreboard.md).

**Not ready for Kiran's bar.** The published build 704 source, rebuilt on the
measuring host, loses the time comparisons listed below; Cove pull fails
HTTP 413. The daemon's largest observed individual-process kernel peak is
**13.87 GiB**, above the **1,000,000,000-byte** limit. Its ready resident
size is about 4.6 GiB. An isolated footprint planner's memory is not the full
service footprint.

Measured 2026-12-13 on Vibux, AMD Ryzen AI 9 HX 370, NixOS x86-64, Git 2.54.0,
Lean 4.34.1 (5045d0056413266e57c625dcd7c365b10e377c52), GCC 15.3.0.
The daemon is a real `mochid serve --hot` on private loopback copies with a kept
flags table and default limits. No production benchmark mutations, GitHub pushes,
cache dropping, or unrelated process control occurred. Heavy cases ran serially
under the shared heavy-test lock, at nice 10; this is a shared host, not a dedicated
microbenchmark machine.

The provided Cove production-copy fixture has 16,894 changes, 291,350,845 store
bytes and 1,271 file blobs. Every initial blob hash matches Git head
`ae6b514e3271286b2c09664dd916b2989c02adf4` (`kiranandcode/cove`, branch `cove`).
Git has 16,894 first-parent commits and 19,062 total DAG commits; Mochi's imported
history is the first-parent history. The original fixture's objects/log hashes
remain unchanged. The prepared conflict case extends that exact byte prefix with
three recorded landings; workspace creation also records the normal merge of its
heads. The Git case contains the corresponding two branches. The live Cove forge
API returned `{"changes":[]}` during the run, so **the pinned fixture's live-server
head could not be independently certified**.

`/dl/v3/head` reported 704 at 08:23 and 09:00 UTC. The tested daemon is a rebuild
of the **unmodified published704 source**, not an obtained production-box ELF.
That missing artifact is already tracked by C27-T-K-R2. The published source SHA256
is `5a54b126d938c2570d199adbf7b2353b016fdde664177946a38d76b506e3a98b`.
The tested binaries are pinned in the saved data; `Main.lean` and `Mochid.lean`
were identical in that source and workspace base 725. These are same-host loopback
measurements, not production-network latencies or a certification of the box ELF.

Wall is the median completed subprocess time; RSS is the maximum kernel peak across samples. MiB = 2²⁰ bytes. Ratios are Mochi/Git; values above 1 lose. For mixed outcomes, wall and ratios use successful samples and failed counts stay visible. RSS includes all attempts. Daemon tree RSS is a sampled sum and double-counts shared fork pages.

| Operation | n M/G | Mochi wall s | Git wall s | Time × | Client RSS MiB M/G | RSS × | Daemon tree MiB |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| clone | 1/1 | 280.875952 | 2.958689 | 94.93 | 28925.57/194.02 | 149.09 | 5531.14 |
| clone-head | 2/2 | 0.371267 | 0.313314 | 1.18 | 34.63/50.17 | 0.69 | 4879.62 |
| pull | 1/1 | 126.923183 **FAILED** | 0.024346 | failed/unpaired | 20023.44/14.38 | 1392.18 | 4820.12 |
| pull-clean | 1/3 | 185.850144 **FAILED** | 0.014922 | failed/unpaired | 20022.80/8.38 | 2389.67 | 5531.14 |
| status | 3/3 | 4.303848 | 0.069586 | 61.85 | 96.72/9.94 | 9.73 | 11567.12 |
| log | 3/3 | 1.235086 | 0.002593 | 476.39 | 139.26/7.84 | 17.76 | 4794.91 |
| show | 3/3 | 2.547122 | 0.003728 | 683.22 | 94.78/7.01 | 13.53 | 4817.47 |
| blame | 3/3 | 0.823195 | 0.439435 | 1.87 | 51.20/128.64 | 0.40 | 4864.64 |
| workspace-new | 3/3 | 6.867177 | 0.085091 | 80.70 | 114.62/37.07 | 3.09 | 4853.91 |
| land | 2/2 | 13.693429 | 0.112754 | 121.44 | 96.67/10.29 | 9.40 | 10183.53 |
| refresh | 1/1 | 192.642381 | 0.095741 | 2012.13 | 96.37/12.34 | 7.81 | 12478.45 |
| resolve | 1/1 | 83.840104 | 0.078748 | 1064.66 | 87.25/9.39 | 9.29 | 10833.37 |
| conflicts | 4/3 | 55.622181 (+1 failed) | 0.008901 | failure; successes 6249.30× | 14.55/6.16 | 2.36 | 10644.42 |
| conflicts-clean | 3/3 | 11.466106 | 0.003431 | 3341.59 | 12.64/5.43 | 2.33 | 10319.09 |

Operations where Mochi loses (equality also fails the strict bar):

- clone: time 94.93×, client RSS 149.09×
- clone-head: time 1.18×
- pull: incomplete/failed (Mochi exit 1 after 126.923183s); no successful time ratio
- pull-clean: incomplete/failed (Mochi exit 1 after 185.850144s); no successful time ratio
- status: time 61.85×, client RSS 9.73×
- log: time 476.39×, client RSS 17.76×
- show: time 683.22×, client RSS 13.53×
- blame: time 1.87×
- workspace-new: time 80.70×, client RSS 3.09×
- land: time 121.44×, client RSS 9.40×
- refresh: time 2012.13×, client RSS 7.81×
- resolve: time 1064.66×, client RSS 9.29×
- conflicts: incomplete/failed (Mochi exit 0 after 12.078217s); successful calls time 6249.30× (failure retained)
- conflicts-clean: time 3341.59×, client RSS 2.33×

The primary comparisons use full-history clone without checkout versus Git bare
clone over `file:// --no-local`; head-only clone with checkout versus Git shallow
clone is a separate row. Pull means updating the store versus Git fetch; refresh
performs the checkout update versus `git pull --rebase`. Status is
`workspace status`; log is the latest 20 entries; show and blame use the text file
`kitty/screen.c`. Workspace creation compares with detached `git worktree add`.
Land and resolve compare with **stage+commit+push**, including those Git steps
inside the timer. Land adds one small file; refresh preserves a disjoint local
edit; resolve chooses content for a real same-line conflict. See the
[harness protocol](../tools/diag/c27-scoreboard/README.md) for exact mappings.

Wall time uses `perf_counter_ns` around an executed, fully waited subprocess,
with stdout written to regular files and output/result checks afterward. No Lean
`tm` timing is used. GNU time records kernel client-command peak RSS, including
foreground descendants by maximum process peak. Read samples span two fresh
server boots and include first accesses; no cache state is silently called warm.
The table prints actual sample counts. Large gaps are clear here; the 18% head-only
clone time gap, from two shared-host samples, needs more runs for a precise ranking.

Daemon table values are 10 ms samples of the owned process tree's summed RSS;
fork-shared pages are counted more than once, and short peaks may be missed.
The 1 GB failure above uses an **individual-process kernel VmHWM**, independent of
that summation. Client RSS and daemon residency are separate quantities. One-off
initial flags preparation took 346.40 s and peaked at9,915,656KiB; rebuilding the
prepared conflict table took 390.94 s and 9,918,208 KiB. Boot costs are saved separately
and excluded from command latency.

The functional gaps are part of the result:

- **Pull cannot complete with default intake limits.** The no-op attempt took
  185.850 s/20,503,348 KiB before HTTP 413; the one-change attempt took
  126.923 s/20,504,004 KiB before the same failure. The client's known-hash list for
  16,894 changes exceeds `Limits.readBody =65536` on `/api/v1/read`. Clone's empty
  known list passes. These are costs to failure, not successful pull times.
- **Read-after-land visibility lags.** Immediately after the conflicting landing
  acknowledged change 16897, a conflicts request planned against generation 2 and
  returned "nothing to resolve" in 12.078 s, while the new landing was flagged.
  That response remains a failed case in the table/data. The first post-resolve
  read likewise returned the old open state; closure was observed after
  76.724 s of probing in addition to the 83.840 s command latency. Stable conflict timing
  first establishes visible open items; post-resolution checks wait for closed
  items. Both visibility probes and their costs are saved outside command timing.
- **Filesystem fidelity differs.** There are 69 mode mismatches: 68 executable files,
  including `dev.sh`, become non-executable, and `terminfo/78` (Git symlink to `x`)
  becomes a regular one-byte file. Blob-byte equality does not establish checkout
  fidelity; this is another dogfooding gap.
- **The advertised mirror workflow is unavailable in this build.** A real
  `mochi mirror` sync returned 404 on the copy; a light production mirror-log
  request also returned 404. No adjacent `mread` is published by the client
  publishing script. No standalone-reader numbers are substituted for the CLI.

All successful shows, clones, workspace contents, refreshed local/remote edits,
and the final chosen resolution were checked. Log entry counts and blame source
lines were checked. Pull failure is retained; no pull equality is claimed. The
same-line conflict was created in both systems and closed by the successful
resolution; input objects/log bytes remained unchanged. Raw observations,
outputs for failed/visibility cases, journals, binary identities, preparation and
boot measurements are in the
[saved results](C27-T-scoreboard-results-704.json).

Reproduce the table without temporary stores:

```sh
python3 tools/diag/c27-scoreboard/report.py coord/C27-T-scoreboard-results-704.json
```

The harness and regression are in
[`tools/diag/c27-scoreboard`](../tools/diag/c27-scoreboard/README.md).
Validation: Ruff check/format clean; 5 pytest regressions pass; unmodified 704
`nice lake build mochi mochid mmapcheck` passes 792 jobs with 6 threads;
`tools/no_sorry_text.py` reports 0. No Lean definitions, theorem statements,
axioms or trusted runtime code were changed by this task.

Board record: C27-T-scoreboard and the concrete follow-ups are in
[`C27-T-scoreboard-worker.json`](C27-T-scoreboard-worker.json). All six records were appended to the canonical board after real refresh to
change 731, preserving its 208 existing entries. The initial conflicted base 725
board side was left untouched; the five new files were temporarily staged and
restored inside the same workspace to permit the guarded no-edits refresh.
