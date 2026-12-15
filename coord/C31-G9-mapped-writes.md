# Mapped land and workspace-new reads

P5 owns these two request kinds. Claim 1505 records the split with P6
(`claude-s4p8`, mapped refresh) and P3 (`codex-s4p3`, parent memory, transport,
and boot lifetime). This change adds nine proved modules and two daemon call
sites. It uses the existing pinned flat table and saved-row producer.

The control and candidate are built from head 1532. Every measurement uses a
fresh private copy of P6's frozen production-1421 fixture: 1,421 landings,
225 flagged rows, 152,583,049 object bytes, and 78,028 log bytes. Its log SHA256
is `87b9355dd5c3f1baae90384794603f1f590010a1e86c2b6a82e44c02f7b96647`.
Objects, log, and the identical flags cache are hash-identical after all runs.
Both fleet locks serialize the copies; the daemon uses pool 1, six Lean threads,
and unchanged resource caps. No own builds, tests, or production requests run
alongside the measurements.

Final order: old mapped, candidate loaded A, candidate mapped A, candidate mapped
B, candidate loaded B. Each copy performs two lands and four workspace-new
requests, plus the original prefix's API and compact-status checks. The private
runner retains the original `full_footprint_bench.py` assertions through
`workspace-after-legacy`; P6's refresh cases are outside this split. The latter
label uses the current client here; no separate legacy binary is supplied.
All five copies complete every request successfully.

The following are end-to-end client wall seconds, including local preflight,
server planning, publication, reply, and workspace writes. Boot and lock waits
are excluded. Ranges cover every repeated request, rather than selected runs.

| Request | Old mapped | New mapped | Loaded | New mapped child peak |
| --- | ---: | ---: | ---: | ---: |
| land | 58.66–64.64 s | 17.20–20.81 s | 11.79–14.45 s | 4.96 GiB |
| workspace new | 9.69–12.31 s | 2.77–3.52 s | 3.72–13.54 s | 0.62 GiB |

The land median is 61.65 → 19.51 s; loaded is 13.32 s. Thus land is still
1.46× loaded: the 1.2× land target remains open. Workspace-new's median
is 11.13 → 2.97 s, below loaded's 6.58 s. Shared-machine contention varied;
these are measured results, not normalized estimates.

Journal plan wall times provide a separate view of the changed term:

| Request | Old mapped plan | New mapped plan | Loaded plan |
| --- | ---: | ---: | ---: |
| land | 53.03–58.77 s | 12.98–14.81 s | 8.96–10.92 s |
| workspace new | 6.92–8.73 s | 0.57–0.80 s | 1.83–2.85 s |

Sampled planning-child CPU time falls from 52.04–58.27
to 12.83–14.65 s for land. These 200 ms
samples are lower bounds. Child high water falls from 6.96 to 4.96 GiB for land
and 2.77 to 0.62 GiB for workspace-new. Loaded checkout runs in the parent;
its absent child sample does not mean zero memory. Parent boot high water is
separate from these request-child figures and is outside this change.

Broad GDB phase probes on the original 1504 executable attributed land CPU to
import reads (5.84/6.02 s), P4 (6.49/6.56 s), snapshot construction (2.71/4.39 s),
reply/report (6.54/7.03 s), retry (about 1 s), and admission (1.64/1.34 s).
Checkout item construction alone cost 4.73–5.44 s; encoding added about 0.04 s.
These diagnostic times are excluded from the wall tables. After the first cut,
a second trace found 7.8–8.3 s in post-landing `declReadsIndexed`, which still
rebuilt file graphs. That finding motivated the advanced-table reply view.

`CheckoutSaved` supplies canonical paths and optional line IDs directly to
checkout. Empty, missing, and other-base rows retain the reference fallback;
negative files retain its conflict sides. `Direct.wsNewSaved_eq` preserves
complete protocol bytes and the server event.

`P4TabRead.on_eq`, `WriteReadCache.graphA_eq` and `fields_eq` supply the same
line answers from the flat table. Array comparisons avoid expanding unchanged
file bodies to byte lists. `SnapshotArrays.snapshot_eq` preserves the complete
snapshot object. `ReplyTabView.view_eq` supplies post-landing declaration lines
from the advanced table. `ReplyTabPlan.checked_eq` derives its validity through
existing `UFlatRetry.advance_ok` and shares that one advancement with retry.
`WriteTreeMemo.reader_eq` and `store_eq` retain only two request-local tree roots;
head and base remain distinct when `headIs=none`.

`ReplyTabPlan.plan_eq` identifies the final planner with `MappedWritePlan.plan`,
whose `plan_eq` identifies it with `UFlatRetry.plan`. `ReplyTabPlan.plan_sound`
retains the original guarded machine and the complete non-land arm. All 40
new core equalities use only `propext`, `Classical.choice`, and `Quot.sound`.
Premises remain the successful load/`RelF2`, original state invariant,
`Rd.Agrees`, `KeyCache.Valid`, `TabIFor`, and canonical saved-row provenance
already maintained by the producer. The original immutable-prefix and shell
IO/ABI contracts remain. No new trust or hash-injectivity premise is introduced.

All 870 pre-existing core Lean files are byte-unchanged. The protected gate
checks 10,132 theorem statements and 173 spec definitions: all change lists are
empty and `meaning_exact` is true. `no_sorry_text` reports 0; TCB checking passes
with 94 entries/119 files; the board is valid. The native old/new probe passes
4,304 cases with zero mismatches, covering changed theorem bodies, negative
files, empty/conflicted trees, stale bases, missing paths, array snapshots, and
declaration lines. Eleven runtime suites, eight publication/restart/damage
cases, and the negative conflicted-row check pass. Mandatory fuzz reports
8 passed, one documented existing expected failure (`C27-R-textgate-scope`),
and zero unexpected failures. Its allowlist and assertions are unchanged.
The new Cove-launcher fixture's stub uses the running interpreter because
`/usr/bin/python3` is absent on NixOS.

Each same-binary loaded/mapped comparison returns **12,779 checks, mismatches 0**.
The old/new comparison retains one expected binary-hash metadata difference;
all 12,778 functional checks match. Literal `flat-parent` and
`flat-parent-stamp-v2` bytes match between old/new mapped copies.
Only the original harness's decoded-and-validated loopback URL metadata rule
is applied. Replies, workspace files, object/log bytes, and other metadata
remain exact.

Full per-request timings, binary hashes, theorem names, gate receipts, and
comparison results are in `coord/C31-G9-mapped-writes-evidence.json`.
Local raw artifacts are `/tmp/mapped-write-p5-final1532-*` and
`.worker/mapped-write-p5/`; the exact tested pair is
`/tmp/mapped-write-p5-candidate1532/bin/`. Default mode is unchanged.
