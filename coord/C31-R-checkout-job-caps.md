# Why fill/check workspace requests hit a 10 s cap

The loaded worker can discard a completed checkout after an earlier land advances
its snapshot generation. Its commit-lane retry uses
`ReplanDeadline.retryBudget = min landHardMs 10000`. A fresh numbered checkout
can take longer than that, even though the configured ordinary budget is much
larger. An unplanned candidate can also enter that bounded retry; the preceding
production journal is needed to distinguish its exact trigger. `attempt=408` is
a daemon-global attempt identifier, not 408 retries.

The deployed `mochi-build-cache-fill` generates `fill-<epoch>` and the deployed
older `mochi-statement-check` generates `chk-<epoch>`. Both call
`mochi-project-env.headws`, which asks the loopback daemon for a latest-numbered
checkout. Their path units run after log changes; the scripts repeat if the log
moves during a run. Current source has a newer statement checker.

The fleet SSH account can read these helpers and the live process arguments but
cannot read the system journal. The lead's exact attempt 408 was not independently
read. The same 10 s stale-generation refusal was reproduced on the copy.

## Controlled reproduction

Locally rebuilt source **1829** (BuildInfo 0), frozen production prefix **1831**,
frontier **1829/1830/1831**. Same binary in both modes, six threads, pool 1,
unchanged 8 GiB private-memory / 600 s caps; both fleet locks held. Production's
configured ordinary budget is 1800 s, but its loaded retry has the same 10 s limit.

A scratch land starts first. While its planning child is alive, admit a numbered
checkout. Loaded pins the old generation while waiting for its pool slot; the
land publishes before checkout commits. Both scratch lands commit cleanly in
both modes, with byte-identical resulting objects/log.

| Case | Loaded checkout | Mapped checkout |
|---|---:|---:|
| First concurrent land + numbered checkout | refused; 45.144 s request, 10.001 s retry | success; 32.255 s request, 9.895 s plan |
| Second concurrent land + numbered checkout | refused; 41.278 s request, 10.319 s retry | success; 28.031 s request, 8.040 s plan |

Loaded logs explicitly show `gen=0`, then `retry ... gen=1 budget_ms=10000`,
and `replanned=1`. Mapped logs show one current-snapshot plan and no retry.
The requested numbered base stays 1831 despite the scratch lands.

## Completed fresh requests

| Request | Loaded server / CLI | Mapped server / CLI |
|---|---:|---:|
| Latest numbered, median of three | 14.689 / 20.104 s | 9.910 / 16.749 s |
| Historical numbered, median of three | 14.511 / 21.811 s | 11.326 / 21.560 s |
| Multi-head view, one pair | refused at 600 s | 26.815 / 31.986 s |

All completed numbered/historical replies, stderr, workspace bytes, modes and
symlinks matched: **23,890 checks, zero mismatches**. Only validated loopback
endpoint metadata is normalized. The concurrent-case numbered contents, base
markers and final stores add **7,950 checks, zero mismatches**. The merged view
has no completed loaded reference comparison: its loaded arm was refused.
After that first complete view pair, further view trials were explicitly cancelled
to avoid repeating the expensive refusal; no completed sample is discarded.

CLI clocks force completion, including client file writes and metadata calls.
Server/planner clocks exclude those client costs. A separate diagnostic native
trace measured 3.859 CPU seconds in numbered checkout construction, including
0.693 s for modes, and another 0.276 s in packet encoding. The merged wire reply
used 12.818 CPU seconds, including 1.585 s in historical tree operations and
0.745 s in modes. These scopes are inclusive and overlap; instrumented wall
times are excluded from the comparison. All probed entries have matching returns.

Observed mapped child HWM: 1.64 GiB for the fresh numbered cases and 3.23 GiB
for the merged view. Loaded child HWM includes fork-shared pages; its 8.25 GiB
RSS observation is not a private-memory cap measurement. No claim that every
phase stays below 1 GiB is made.

## Disposition and replay

**Mapped fixes the reproduced refusals without increasing a cap.** `workerFoot`
selects the current snapshot when a request reaches its turn and plans once.
It does not perform the loaded speculative-generation retry. This is not a
promise that every checkout completes within 10 s; the historical mapped
request above exceeds 10 s and succeeds within its ordinary budget. No new
runtime function, theorem statement, Spec definition or trusted primitive is
needed for this result. Existing `CheckoutNumbered.plan_sound` and
`MergedCached.ws_sound` keep their existing load, invariant, reader-agreement,
key-cache and flat-table assumptions.

To replay, copy the append-only production log before objects to a private store.
Run source 1829's daemon with `serve --hot --plan-pool 1`, explicitly selecting
`--no-mapped` or `--footprint`. Make a numbered `edit` workspace, append to its
README, start its land, then create `fill1 --base N` while that daemon's planning
child is alive. Inspect `retry`, `budget_ms`, generation and request lines. Run
serially under both fleet locks. Private drivers, frozen binaries, raw replies,
journals, traces and manifests are retained under `.worker/p7-ws-timecap`; their
hashes and the complete counters are in the [evidence](C31-R-checkout-job-caps.json).
No benchmark request was sent to production.

Production was confirmed mapped at 04:29 UTC: published client 1832 and the
live daemon argv both checked. The earlier 1797/loaded observation describes
the rollout delay, not the current reader. The exact original attempt408 still
cannot be independently attributed because the fleet SSH account exposes no
system journal records.

## Slow mapped agent status (lead follow-up)

Lead reports `v67`, request79, at **1,800.112 s** (the hard cap) and
`p7-ws-timecap-20261217` at **565.140 s**, both logged `answered`. The latter
is our completed `workspace new --from` carry, reading old base1829. Lead
counted 314 answered requests and 4 cap refusals over the surrounding 45 minutes;
these figures are lead observations, not an independent journal count. Its
`Main.statusText` helper bypasses `postStatusRefs` and sends a full `/api/v1`
status request. The full `/api/v1` route is classified as a land-class protocol request.
Although status is read-only, it enters `planFoot` and its full mapped planner
under the ordinary land hard budget (1800 s in production). That path rebuilds
the numbered base's tree and file graphs/op lookups instead of using the
canonical basis already prepared at checkout. The separate GET/read router
uses `planBoundedForge`; it is not the path taken by these full requests. The normal compact route uses that exact basis.
The non-refresh/non-resolve
fallback passes through `planMemoKeys` → `planNativeKeys` → `planIndexed` →
`planUncached` → `statusB`. `statusB` calls `readFilesB`, reconstructing the
historical tree and each file's graph/line texts through the bare reader,
without using the prepared status basis. The read-router's `statusKeyB` is a
different branch; these full requests never reach it.

`answered` does not imply success here: `handleFoot` emits it after
`serveFootWire` or the protocol planning branch returns, including a
time-cap/busy response or an encoded protocol failure. For the reported full
requests, a failed `planFoot` attempt is still followed by `endReq answered`.
The fleet account still exposes no journal rows, so v67's exact base and
inner phase have not been independently established. Its reported route
shares this slow path; the report does not claim a profile of request79.

The fix reuses `statusBasisInFoot` and `StatusBasis.plan` for full requests,
retaining the old route when no canonical basis exists, and sends the carry
helper through `postStatusRefs`. `FullStatusBasis.attempt_eq` proves equality
to the exact `MappedRefreshQueries.plan` used by `planFoot`, and
`FullStatusBasis.plan_eq` covers the mapped read router as well. Both preserve
the complete old plan under its existing snapshot relation/invariant,
flat-table agreement, main membership and exact canonical-basis premises.
Both use only `propext`, `Classical.choice` and `Quot.sound`. No cap is changed.
Same frozen production prefix, byte-identical 38,914,740-byte request:

| Mapped status | Before | After |
|---|---:|---:|
| Full request | refused at 600.625 s CLI / 600.022 s server | success 0.943 s CLI / 0.056 s server |
| Existing compact reference | success 0.145 s CLI | success 0.309 s CLI |

New full and compact stdout/stderr match the old compact reference exactly;
both stores remain unchanged (**7 checks, zero mismatches**). These are one
completed sample each, locally rebuilt source1829 before and1854+fix after.
The relevant old dispatch/basis definitions are byte-identical across those
bases. Part of the initial build overlapped the old request, so this establishes
a cap refusal versus a successful subsecond response, not a precise speedup
ratio. Its original full request remains available for replay.
The canonical basis was already warm (as in our production carry); its cold
historical preparation took 7.019 s before and 6.829 s after. Observed new parent
RSS during full status was 0.67 GiB, excluding boot's earlier HWM; the 200 ms
sampler cannot bound a very short fork's peak. The final regression checks **32 cases with zero mismatches** in loaded and
mapped modes: full/compact text and JSON, carry of edits/additions/deletions,
retention of unrelated upstream files and the source workspace, unknown-base
refusal and conflicted-base fallback. The shared mapped CLI/conflicts test adds
**158 checks with zero mismatches** and no route refusals. Final gate results
follow in the evidence.

## Safe integration

The original checkout comparison's canonical checker passed against authentic
baseline1828 and each head1829/1830/1831, with no existing statement, Spec
definition, approved or meaning changes. Its private join was never pushed.
An ordinary production refresh later refused at the memory cap: mandatory
backup/full diff confirmed zero writes and all three task additions intact.
That separate mapped-refresh gap is posted to P6b/P3 on the board. No retry.
Mochi's real `workspace new --base1839 --from` then carried those additions
byte-identically into `p7-caphead-20261217-0445`. The old source remains intact;
no source files or private changes were copied between workspaces by hand.

The regression also exposed a pre-existing carry failure: if source status
is unavailable, `--from` can exit successfully with zero edits carried. Source
files remain intact. This is recorded separately as
[C31-R-carry-status-refusal](tasks/C31-R-carry-status-refusal.json), with the
default follow-up to refuse clearly instead of assuming a clean source.

Change1841 consumed base1839 before publication. The head guard stopped
without landing. Mochi `--from` carried all nine edits into a fresh1841
checkout; P2's concurrent Main/Mochid/TCB hunks were reconciled, and the
result was verified against an exact Mochi1841 reference checkout: removing
only our small hunks recovers every upstream byte. No source file was copied
between workspaces. Integrated gates use the official local build cache.

## Parent hard-read exit (top-priority follow-up)

Lead reports mapped1832 PID727776 exited75 at06:51:47 box time, with only
`a read exceeded the hard time cap; exiting`; systemd was ready06:52:01.
The fleet account cannot read that journal, so the precise request is unknown.
In the mapped dispatcher, only `serveStatusRefsFoot` registered reads in this
watchdog: compact status, canonical basis, and diff-basis. The unrelated full
`/api/v1` status planner uses a bounded planning attempt and does not register
there; request79's 30-minute status cannot by itself explain this exit.

The mapped wrapper waited for a basis child allowed the **landing** budget
(1800 seconds in production), while the parent watchdog allowed the **read**
budget (120 seconds by default). Its successful child wait was therefore
enough to kill the daemon first. On any child failure it also fell back to an
uncapped historical reconstruction in the parent. Saved-row canonical bases,
status comparison/reference packing and basis response encoding ran in the
parent too. Loaded mode additionally performs forge replies, CLI replies and
canonical status construction in parent tasks. Other normal mapped pure read
replies already use `wireFoot`; explicit `--plan-in-process` runs them locally.

The repair sends cold saved/historical status and diff bases, and status/basis
reply rendering, through the existing bounded read fork. Pool admission and
all phases share one read deadline; no budget is increased. Child cap/fork/
packet failure returns a refusal without an uncapped parent retry. Immutable
cache hits, bounded packet decoding and cache updates remain in the parent.
Default mapped child waits no longer enter the raw parent watchdog. Parent
reads retain their safety watchdog with the **real journal id, kind, workspace,
elapsed time and budget**; basis kinds distinguish status-basis and diff-basis.
`FullStatusBasis.basis_packet_eq` and `diff_packet_eq` prove successful packet
contents equal the old parent fallback under the original load, invariant,
reader-agreement and valid key-cache premises, with only standard axioms.

The regression uses a 3 MiB scratch fixture, read cap250ms, landing cap5000ms,
and SIGSTOP of its own basis child. The original source1839 binary exits75
with the anonymous line. The repaired binary sends503 time-cap, stays alive,
answers `/api/project` and preserves objects/log byte-for-byte. A separate
explicit in-process run deliberately holds a large response open and verifies
that its remaining safety exit names the real request. No production load or
cap adjustment was used. `mapped_read_cap.sh` adds both checks to every landing.

Before publication, main merged1841 into1842 and advanced to1846. A fresh
Mochi1846 reference and `--from` carry preserved all eleven edits exactly;
only P6b's upstream Main flat-prefix import/builder delta was reconciled.
Reversing that contextual patch recovers the carried Main bytes exactly.
Upstream Mochid and TCB bytes were unchanged1841→1846. Final integrated
gates use this1846 workspace; no refresh, source copies or old-base tree
resolutions were performed.

Main merged1846 into1848 during gates. A second real Mochi carry kept all
eleven edits byte-identical. Contextual integration retains P2's resolve
effect reporting, itemsc's refresh diagnostics and P5's mirror holds;
reversing each upstream patch recovers the carried source exactly. Final
verification and publication use1848, without source copies or refresh.

Main advanced to1854 before publication. A backed-up refresh refused at
the server memory cap; the complete recursive diff was empty, and it was
not retried. A real Mochi `--from` carry into1854 preserved runtime/proof/
test bytes. Contextual integration retains P6b's text-index initialization
and Kraken's bounded compact flags recovery, with exact reverse checks.
Final integration checks use1854. Normal concurrent edits are merged by
Mochi; actual conflict flags require refresh before resolution.

## Fork-local flags checker

Integration1854 exposed a second fork-boundary issue in the mandatory
incremental-import regression. Its land plan finished in5ms, then the
new flags-recovery child waited in a futex with zero CPU for minutes.
`ColdKeysTasks` submits regular task-pool jobs for batches of six keys;
the raw fork does not recreate parent worker threads. The fork callback
now calls `ForkFlags.cold`, using the existing sequential reference collect.
`ForkFlags.cold_eq` proves unconditional equality to `ColdKeysTasks.cold`
with standard axioms. Cache policy, serialization, caps, core checker and
the parent's parallel entry remain intact. No new FFI is used.
The exact same ten-test incremental-import fixture passes in10.174s.
This existing permanent regression remains in the mandatory runner.

A source guard compares all4098 existing source files against the pristine1854
Mochi checkout. Only Main/Mochid/TCB and two board files with identical JSON values differ; among the existing Lean files, every other
path is byte-identical to the reference, and all27 existing Mochid
theorem headers match exactly. This supplements the kernel checks.

Final source verification: default/native builds (six Lean threads), all five new theorem
axiom reports, text gate (0 findings), TCB and board checks, mandatory fuzz
regressions (32 pass, one documented expected failure, zero unexpected),
socket/loaded/mapped remote tests, workflow and limits all pass. The final
compiled binary repeats the same full request successfully with byte-identical
stdout/stderr; its complete sample and binary hashes are in the evidence.
