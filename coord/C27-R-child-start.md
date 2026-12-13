# C27-R-child-start: boot work behind the process-start gap

codex-s4p2, 2026-12-13. Baseline source and production-copy main: 677;
coordination/claim: 678, on C27-R-planlane and C27-R-child-start.

The measured 60.51 seconds was **daemon start to child start**, including boot
and any earlier requests or idle time. It was not a request's fork latency.
The historical child started about 22:16:11 CET on December 12, before this
worker's request log was created at 22:18:25 CET. Its request id was unavailable
because journal access was denied. The original concurrency report and the
planlane probe documentation now state this distinction.

Link's 14 seconds is another quantity: `docs/mochid.md` records mean complete
planning times of 47.4 seconds in a child and 33.2 seconds in-process. That
includes the forked plan's computation and return, rather than startup alone.

The copy reproduces a long boot (an initial run took 57 seconds). Once ready,
the first conflicts command's child starts within 26–128 ms of the **client
command** starting; that interval also includes the client and transport.
The server's gate/rows/preparation counters are zero. The warm flags table is
identical in all comparisons. There is no measured minute-long per-request
pre-fork gap in these runs.

## Cause and change

Boot validated and parsed the file through list codecs, then loaded the state
through `FState.load`. The recovered observation also materialized every frame
as lists, although the shell's `emit` branch discards that observation. Those
lists were live while the loaded state was constructed.

The fix uses the existing proved array codecs for WAL boot validation and
framing, and `FState.loadB` for the snapshot. It also obtains the clean-boot
continuation without constructing the unused observation. The new helper's
soundness theorem proves that this is precisely the continuation of the old
machine's next `emit` step. Audit events still use the existing `performAll`.

Only the BootT import and a small boot guard change in `spec/Mochid.lean`.
The planning pool, admission, pinned bundles, FIFO validation and commit code
are unchanged. Both shared-file edits were reported to the lead before editing.

Native component probes on the same copy returned equal results:

| Component | List implementation | Array implementation |
| --- | ---: | ---: |
| Clean-file validation | 7.923 s | 1.429 s |
| Frame payloads | 3.213 s | 2.513 s |
| Loaded state | 22.142 s | 20.355 s |

Input conversion took about 2 seconds separately. These isolated timings include
releasing temporary results and are not additive daemon phases. The observation
shortcut also avoids the frame lists' allocation and lifetime during boot.

## Controlled production-copy measurement

Four fresh processes, baseline/fix/baseline/fix, one at a time at nice 10 on
aws-dev, with the same source-677 store, CLI, kept table and pool of 8:

| Metric | Baseline | Fix |
| --- | ---: | ---: |
| Exec to readiness, two runs | 44.413 / 52.230 s | 27.438 / 31.816 s |
| Mean exec to readiness | 48.322 s | 29.627 s |
| CPU at readiness, two runs | 44.13 / 51.71 s | 27.20 / 31.67 s |
| Largest parent peak RSS | 6,448,872 KiB | 3,963,144 KiB |
| First child after client command | 52.6 / 26.2 ms | 32.1 / 128.2 ms |

The measured boot reduction is **38.7% (1.63×)**, with peak parent RSS falling
from **6.15 to 3.78 GiB**. RSS uses the kernel's process high-water mark, sampled
through `/proc`; it is not a sum of fork-shared RSS. The parent CPU times track
the elapsed times, identifying CPU work rather than a scheduling delay.
The daemon still holds a loaded state; this is not the mapped Cove under-1-GB
result, nor a reduction of the separately measured 14-second planning overhead.

Each startup probe deliberately caps the conflicts plan at 3 seconds after boot.
The replies are identical cap refusals and objects/log bytes remain unchanged.
The sampler uses `CLOCK_BOOTTIME`, matching `/proc` start ticks. An initial
diagnostic run mixed clock origins; its child-to-client field is excluded from
the controlled results. Its within-clock boot duration remains a diagnostic.

A successful one-line landing was also replayed on two fresh copies, before
and after the final fix. Both landed change 678, flags clean. Exact comparisons
of the printed landing/workspace replies, all 1,271 user files, workspace
state metadata, objects/log bytes and ordered audit events (only `ts` removed) print **`mismatches 0`**.
Planning itself remained about 93 seconds in both runs; the fix targets boot.

The final base-691 binary repeats that landing with **all eight checks passing,
`mismatches 0`**, including workspace base/read/creation/start metadata. Each
workspace remote URL is checked against its own test daemon's address. This run
boots in 38.189 s (37.54 s CPU), with parent peak 3,950,124 KiB (3.77 GiB).
Its landing child starts 2.150 s after the client command, including client and
transport work; gate/rows/prep are 1/0/0 ms. Planning takes 111.639 s. This
single merged-head run verifies integration; the alternating source-677 runs
above provide the controlled performance comparison on this shared host.

## Proofs and assumptions

`Mochi/Crash/WalBootB.lean` proves `bootFrames_eq`, `bootValid_toList`,
`bootValid_size`, `fastOKB_eq` and `walBootNext_eq`. The last theorem equates
every WAL call, continuation and observation, including recovery/error states.

`Mochi/Remote/BootT.lean` proves `SnapT.boot_eq_bootB` (every snapshot field),
`dNextT_eq_bootT` (every daemon transition), `fastBootNext_eq` (the old clean-boot
continuation projection), and `fastBootNext_sound` (the old machine emits and
continues to exactly that state). The two compiler substitutions are proved
equalities; the existing definitions remain intact.

All statements are unconditional and add no model assumptions. The nine-theorem
audit reports only `propext`, `Classical.choice` and `Quot.sound`. Existing Lean,
IO, mapping and child-isolation runtime contracts are unchanged; no new foreign
primitive, axiom, `implemented_by`, `sorry` or `native_decide` is introduced.

## Gates and reproducibility

The final code is integrated on fresh base **691**, preserving its current pool,
admission, read-lane and pull changes. Removing only the BootT import and two-line
boot guard reconstructs the exact current-head Mochid source. The final
daemon/client/facts build passes (794 jobs); default
`env LEAN_NUM_THREADS=6 nice lake build` passes (500 jobs).
`no_sorry_text` reports 0 across spec/machine/tools/viewer; TCB check passes
(74 entries, 91 files). The nine boot proofs still use only the standard axioms.
All Mochi module source hashes match those used for the successful statement
gate; the only later spec source difference was planner's admission sizing in
Mochid, which this fix preserves.

Before integrating concurrent landings, all 572 pre-existing non-Mochid Lean
source files retained their source-677 hashes. Removing just the documented
import/guard from Mochid reconstructs its original hash. The fix therefore
changes only that shell path and adds the two proved modules.

The statement gate checks 7,066 existing theorem statements and 173 spec
definitions: no changes, `meaning_exact: true`. The remote suite passes all 42
commands; the limits suite passes admission, child time/memory caps and restart
checks. The default crash test passes 20 edits and two quiet restart checks,
but happened to kill no daemon. A second run shortens only the test harness's
random delay to exercise crashes: **60 edits, 386 attempts, 370 daemon kills,
10 retries returning the original change, six quiet-point checks**, all passing.
Every acknowledged landing is present exactly once. The test source is unchanged.

Reproducers: `tools/diag/c27-child-start/{probe,compare}.py` and the native
`trace/` package. The comparison script independently reproduces all eight
checks and prints `mismatches 0` for the completed pair. Raw logs/results are retained in the aws-dev worker directory
`.worker/c27-child-start/`; the compact measured evidence is committed beside
this report. All tests used copies or fresh scratch stores. Box diagnostics were
read-only. No deployment, service restart or direct filesystem change was made
on the production box; workspace and landing operations use Mochi.
