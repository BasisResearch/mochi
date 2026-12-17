# Mapped land clears the 1.2x loaded gate

Source **1821**, rebuilt locally, on a private frozen production prefix 1745
(3,833 files), at the unchanged **8 GiB / 600 s** caps. Five alternating
loaded/mapped pairs all succeeded cleanly. No production planner change is
needed for the measured clean-land case.

| Median of five completed lands | Loaded | Mapped | Mapped / loaded |
|---|---:|---:|---:|
| Complete CLI call | 23.871 s | 20.412 s | **0.855x** |
| Complete server request | 20.724 s | 17.680 s | **0.853x** |
| Native planner/child boundary | 19.550 s | 14.687 s | **0.751x** |

All **19,225 comparisons matched**: complete replies and stderr, resulting
objects/log, workspace contents, executable modes and symlink targets. Only
the validated loopback endpoint differs in remote metadata; every other byte
is compared. Every call appended a new change and advanced the workspace base.
There were no cap refusals, retries or observed replans. Input hashes remained
unchanged. Per-pair CLI ratios were **0.776, 0.889, 0.857, 0.790, 0.893**;
none is discarded.

The quoted 1.4646x result belongs to source 1532, before P5's shared-tree and
positive-text cache follow-up, which already measured 1.1447x on 1572. This
report supplies a current reference for P6b's every-command matrix. P6b retains
refresh, treeAdvance diagnostics and the selector/deployment decision; P3
retains flags/cache publication and P5 the shared readers/lane. No production
reader, parent or transport definition was edited here.

## Where the mapped plan spends time

One separate native trace of the same 1821 executable completed the same kind
of fresh land. GDB observed existing coarse entry/return boundaries without
inferior calls or source/executable edits. These are **inclusive task CPU**
times; nested rows overlap and must not be summed.

| Existing native scope | Task CPU |
|---|---:|
| Complete pure planner callback | 11.237 s |
| Head memoization | 1.677 s |
| Build/read graph, including text prefetch | 1.617 s |
| P4 preparation (`P4TabRead.on`) | 1.553 s |
| Canonical tree head, inside head memoization | 1.473 s |
| Reply, including declaration reads | 1.091 s |
| Snapshot (`SnapshotArrays.snapshot`) | 1.028 s |
| Field preparation | 0.859 s |
| Positive text prefetch, inside graph construction | 0.562 s |
| Declaration reads, inside reply | 0.487 s |
| Retry check | 0.426 s |
| Admission | 0.353 s |

The measured costs are distributed across those existing terms. The older
1.46x result does not describe the current measured comparison.
The instrumented trace is diagnostic only; none of its wall times is used in
the five-pair speed claim. Its callback accumulated only 7.8 ms of scheduler
wait. Full counters and all scopes are in the [evidence](C31-G9-mapped-land-p7.json).

## Memory and method

| Observed maximum during timed lands | Loaded | Mapped |
|---|---:|---:|
| Parent resident RSS | 7.114 GiB | 0.859 GiB |
| Planning-child kernel HWM sampled | 7.156 GiB | 3.258 GiB |
| Simultaneous parent+child RSS | 14.135 GiB | 3.979 GiB |
| Simultaneous parent+child PSS | 8.216 GiB | 3.572 GiB |

RSS double-counts fork-shared pages. Samples are 200 ms apart and can miss a
short-lived final peak. The mapped parent's boot HWM was 3.084 GiB, distinct
from its resident memory during the timed lands; this is no claim that every
phase of the process stays below 1 GiB.

Both arms use the same frozen binaries, pool 1 and six Lean threads, with no
memory/time overrides. Boot and workspace creation are outside landing time.
Both daemons remain resident, requests run serially, and the inactive arm's
memory observer is paused. `monotonic_ns` waits for the complete client call
and effects. The [runner](../tools/diag/c31-mapped-land/README.md) preserves
raw replies, journals, memory samples, input/binary hashes and every pair.
This is a clean numbered-base README edit, not a claim about stale or
multi-head land latency, concurrency, production hardware, or a deployed box
binary. The local BuildInfo stamp is 0; the checked source base is 1821.

The earlier controls are retained: source 1817 sequential arms measured 0.7115x
with 15,415 matching checks; a five-pair control continuously sampling the
inactive parent measured 1.1666x, with 19,225 matching checks and two individual
pairs above 1.2x. Observer policy and setup differ. No isolated runtime speedup
is attributed to a harness change or to the refresh-only diagnostic added
between 1817 and 1821.

## Proof and gates

This landing adds diagnostic Python and documentation only: **no Lean source,
existing statement, Spec definition or trusted production primitive changes**.
The fresh library/native builds recheck `LandTreeMemo.reader_eq`, `plan_eq`,
`plan_sound`, `LandTextCache.reader_eq`, `plan_eq`, `plan_sound`, and
`ReplyTabPlan.plan_sound` with only `propext`, `Classical.choice`, `Quot.sound`.
Their existing successful-load, invariant, reader-agreement, key-cache and
flat-table premises remain unchanged; positive text-cache reader identity is
unconditional.

Default build (900 jobs) and native mochi/mochid/mogi/leanfacts build (1833 jobs)
pass. `no_sorry_text: 0 found`; TCB file check: 98 entries/129 files; board:
431 items with no errors. After refresh to 1826, mandatory fuzz regressions pass: 25 passing, one
documented expected failure (`C27-R-textgate-scope`), zero unexpected failures.
Existing socket-activated, loaded-daemon and mapped-daemon remote suites and
the agent workflow suite all pass. Export comparisons are disabled.
## Integration

The canonical checker independently checked the joined tree against authentic
1817 and each of 1822–1825, with exact meanings and no existing statement or
Spec definition changes. P5 subsequently joined production as 1826. P7 refreshed
to single production heads 1826, then 1827, each with a complete workspace backup,
full post-refresh comparison and all six staged files preserved byte-for-byte.
All five runtime gates passed again at 1826; 1827 changes deployment tooling
and documentation only. The final mandatory regression repeat at 1827 also passes: 25 passing, one
documented expected failure and zero unexpected failures. Performance numbers remain from source 1821.
