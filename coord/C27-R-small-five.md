# Whole small lands: head 1141 versus 1097, with one native compiler

Head 1141 wins all five alternating pairs against 1097. Median complete HTTP
is **18.82 → 12.12 s (35.6% lower)**; median planning is **17.10 → 10.21 s
(40.3% lower)**. Median paired head/control ratios are **0.671 HTTP** and
**0.644 planning**. This compares the two source revisions, including their
intervening changes.

The next snapshot refinement wins all five pairs against the same head controls.
Median HTTP is **12.12 → 10.51 s (13.3% lower)**; median planning is
**10.21 → 9.01 s (11.8% lower)**. Its median paired ratios are **0.910 HTTP**
and **0.910 planning**. The candidate changes the cached snapshot comparison;
[its proof and native phase evidence](C27-R-small-snapshot.md) are separate
from the revision comparison.

A is 1097, B is unmodified head 1141, and C is 1141 plus the two-proof snapshot
refinement. The five B observations are shared between the two comparisons.
Both adjacent pair orders alternate. Every row is a fresh successful land.

| Group | Actual order | A HTTP s | B HTTP s | C HTTP s | A plan s | B plan s | C plan s |
|---|---|---:|---:|---:|---:|---:|---:|
| 1 | A / B / C | 35.591 | 16.535 | 10.507 | 32.003 | 13.676 | 9.007 |
| 2 | C / B / A | 15.080 | 10.786 | 9.813 | 13.665 | 9.246 | 8.411 |
| 3 | A / B / C | 31.469 | 10.326 | 10.309 | 28.365 | 9.055 | 8.843 |
| 4 | C / B / A | 18.058 | 12.117 | 11.025 | 15.846 | 10.212 | 9.595 |
| 5 | A / B / C | 18.817 | 13.542 | 11.247 | 17.103 | 11.746 | 9.762 |

All three images were locally rebuilt with **GCC 15.3.0**, six Lean threads,
all project native outputs removed first and native cache downloads disabled.
Every project object reports that compiler; compiler, driver and flag hashes
match. Four unchanged hot functions also have matching normalized machine code
between B and C. Kernel-checked objects and generated C were retained. These
are measurements of explicit local rebuilds on this machine.

This control is necessary: the first locally rebuilt images mixed cached
Clang 22.1.4 objects with changed GCC objects. Identical generated C had different
native code. The original 1106-versus-1097 numbers, including the 19.2% median
HTTP reduction, remain in the evidence as **compiler-uncontrolled historical
observations**. They are superseded by this table. The final ELF's compiler
comment union alone did not reveal which compiler built each project module.

The immutable full production-history clone contains changes through 1105,
plus one private empty `mochi merge-heads` change 1106. Its content is unchanged.
The generated request changes one README line: 2,271 files, 24,600,608 workspace
bytes and 188 flagged rows. Capture requires exactly one frontier head. The
first attempt on the unmerged clone refused duplicate directory placements,
committed nothing and is excluded from all land timing summaries. Its receipt
and unchanged-store hashes are retained; no conflict guard was weakened.

Each arm starts a fresh loopback loaded/hot daemon and reflinked store, pool 1,
the same caps, request and flags. Boot and request preparation are excluded;
the entire HTTP response is forced. No own builds or cache publication run
during the series. All fifteen receipts are fresh clean copy-local change
1107, generation 0, concurrency 1 and zero replans. Complete replies, objects,
logs and saved flags match by exact streaming byte comparison: **56 non-self
comparisons, mismatches 0**, plus matching hashes.

The first group ran during substantial shared-host contention (load average
peaked near 66). All groups, including that group and the third slow A arm,
are included. Scheduler and cgroup counters accompany every result. All observed
nice values are 10; recorded CPU quota throttling is zero. Sampled CPU and
queue counters are lower bounds.

Maximum individual sampled RSS is **5,578,092 KiB (5.32 GiB)** for this loaded
Mochi-history copy, including fork-shared pages. RSS is not summed. Per-arm
peaks are retained. No production benchmark landing or Git comparison is made.

[Structured evidence](C27-R-small-five-evidence.json) retains every raw timing,
receipt, fingerprint, pair ratio, compiler manifest and historical control.
[The harness](../tools/diag/c27-small-five/README.md) describes reproduction,
fresh native compilation and the sharing-state trap in standalone profiles.
