# Flat cache publication after a mode change

A land that changes modes appends the content change and a chmod companion together. The single-step update cannot reuse its parent table when publication skips over the content change. The new producer checks that every change since the previous table has exactly the preceding change as its sole dependency. On a chain of at least two changes ending at the requested tip, the producer reads current paths and reuses positive line IDs for files untouched throughout the chain. A write, a negative row or a missing file requires reading the destination. Ordinary single steps and divergent histories use the prior producer.

## What Lean checks

Under the load, state, reader, key cache and canonical previous-row hypotheses used by FlatBootReuse.advance_eq, ChainRows.advance_eq proves equality to PrefixMemo.advance. ChainRows.produce_eq proves equality for the encoded child packet too. Both the child and the transport failure path use these functions. Disk format, cache provenance, durability and acknowledgment order are unchanged. The proofs do not validate the filesystem or claim a latency bound.

## What the tests check

The two-object regression edits content, changes a mode, renames, adds and removes files, and compares the published flat table byte for byte to a cold rebuild from just objects and log. It checks the next warm checkout’s files and bits. Both builds passed nine publication, restart, append and damage cases and thirteen nonlinear checkout comparisons.

## Isolated comparison with change 1987

Use `python3 tools/remote/perf/land-bench.py MOCHI BEFORE AFTER NEW_DIR` with `--combined` for the 512-file run or `--per-kind 1024` for the 2,048-file run. Combined edits change content and mode on the same file. Mode edits toggle the bit alone. Content rows provide controls. Each store contains equal numbers of Markdown and Lean source files. These runs cover editing and landing source. They exclude elaboration. Server, client wall, phase times and sampled parent-plus-child RSS show before → after medians in ms and MiB. Each fresh cell has five observations after warmup and each older cell has three. The adjacent JSON includes hashes and samples, including the concurrent pair. Serial receipts, store growth, file hashes and executable sets matched across restarts.

| Files and workload | Base | Source | Server | Wall | Queue | Plan | WAL | Publication | RSS |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| 512 content | fresh | doc | 47 → 46 | 91 → 90 | 0 → 0 | 18 → 18 | 8 → 8 | 18 → 17 | 79 → 81 |
| 512 content | fresh | lean | 74 → 70 | 118 → 112 | 0 → 0 | 35 → 35 | 17 → 13 | 19 → 17 | 88 → 87 |
| 512 content | older | doc | 82 → 81 | 124 → 124 | 0 → 0 | 43 → 44 | 9 → 8 | 27 → 28 | 85 → 86 |
| 512 content | older | lean | 100 → 97 | 143 → 140 | 0 → 0 | 58 → 59 | 9 → 7 | 29 → 28 | 92 → 93 |
| 512 combined | fresh | doc | 135 → 123 | 177 → 165 | 0 → 0 | 84 → 86 | 14 → 11 | 28 → 18 | 100 → 100 |
| 512 combined | fresh | lean | 138 → 129 | 181 → 171 | 0 → 0 | 86 → 87 | 11 → 11 | 31 → 19 | 101 → 101 |
| 512 combined | older | doc | 164 → 170 | 216 → 214 | 0 → 0 | 103 → 102 | 7 → 8 | 39 → 43 | 106 → 112 |
| 512 combined | older | lean | 160 → 165 | 203 → 208 | 0 → 0 | 99 → 102 | 9 → 8 | 36 → 39 | 106 → 112 |
| 2048 content | fresh | doc | 187 → 184 | 268 → 265 | 0 → 0 | 147 → 148 | 9 → 9 | 21 → 20 | 226 → 225 |
| 2048 content | fresh | lean | 262 → 271 | 342 → 352 | 0 → 0 | 221 → 223 | 11 → 19 | 20 → 21 | 250 → 250 |
| 2048 content | older | doc | 357 → 363 | 446 → 446 | 0 → 0 | 275 → 282 | 9 → 9 | 64 → 64 | 237 → 236 |
| 2048 content | older | lean | 421 → 424 | 510 → 506 | 0 → 0 | 340 → 341 | 8 → 9 | 62 → 63 | 261 → 261 |
| 2048 mode | fresh | doc | 890 → 653 | 980 → 737 | 0 → 0 | 734 → 577 | 14 → 17 | 103 → 30 | 266 → 267 |
| 2048 mode | fresh | lean | 757 → 655 | 844 → 737 | 0 → 0 | 600 → 576 | 15 → 13 | 99 → 30 | 266 → 267 |
| 2048 mode | older | doc | 919 → 862 | 1016 → 946 | 0 → 0 | 705 → 664 | 9 → 8 | 123 → 115 | 254 → 287 |
| 2048 mode | older | lean | 865 → 839 | 952 → 921 | 0 → 0 | 679 → 656 | 7 → 8 | 109 → 104 | 253 → 277 |

The 2,048-file mode run also had different planning medians, so attributing the whole wall-time change to publication would overstate the result. Peak sampled simultaneous RSS on that arm rose from 269 to 288 MiB. The benefit applies to fresh two-object submissions with a linear history. The older mode cases branch, use the prior producer and showed variation including slowdowns. RSS counts shared pages more than once. No production replay or service change was performed.
