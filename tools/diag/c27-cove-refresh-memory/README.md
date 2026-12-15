# Refresh request memory and action equality

From this directory, with six Lean threads:

```
LEAN_NUM_THREADS=6 nice lake build refresh_memory_check
.lake/build/bin/refresh_memory_check
```

`Reference.lean` compiles the previous complete planner before importing the
new compiler equality. The candidate compares complete encoded plans, including
refusals, store batches, all client/server actions, and their order. Fixtures
include missing snapshots/text, malformed or duplicate paths, file/tree conflicts,
invalid bases, no tables, hot/non-hot modes, and identical text with new line IDs
or a replacement inode. Binary sync/drop/keep is checked separately, so it does
not enter the existing invalid-UTF8 text conflict renderer (board
`C27-R-binary-conflict-render`). Count successful refreshes as well as cases.

The existing `../c27-cove-dogfood/bench.py` measures the seven full client commands
on fresh private hosted-Cove copies, including whole-workspace backups and full
diffs before/after every refresh. Reports contain client high-water RSS and
100ms samples of daemon-parent/child private and proportional memory. Add only
simultaneously sampled PSS; adding fork-shared RSS double-counts the state.

Compare a frozen binary from the previous head and this head on the same fixture.
Run performance separately from builds, audits, integrations, or other own replays.
The report in `coord/C27-R-cove-refresh-memory.md` records the source heads,
proofs, measured phases and peak memory. No production Cove write is needed.
