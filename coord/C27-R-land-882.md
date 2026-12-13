# Big and small landing latency on source 882

The corrected kraken-land7 big land is already within about 2× of a small
landing on source 882: **17.701 s versus
10.935 s mean planning, 1.62×**.
Complete HTTP means are 18.687 s versus
11.779 s, 1.59×. Per the lead's
stop condition, this stage adds evidence and a diagnostic receipt helper;
there is no further server optimization, new theorem or assumption.

| Serial order | Plan (s) | Full HTTP (s) | Boot, excluded (s) | Peak individual RSS (GiB) |
| --- | ---: | ---: | ---: | ---: |
| big1 | 17.199 | 17.978 | 42.497 | 4.851 |
| small1 | 10.738 | 11.468 | 47.712 | 4.730 |
| small2 | 11.132 | 12.089 | 45.715 | 4.723 |
| big2 | 18.203 | 19.396 | 47.820 | 4.845 |

All four requests made a **fresh clean change 795**, exit 0, with one planner
child, concurrent 1, gen 0 and zero replans. Both repeated arms have identical
complete replies, objects and logs. The big response and final store also
match the earlier 843 control. The original 795 comparison preserves all 450
ordered reads and the complete 2,590 edits/texts; only the deliberate intent
retag differs: **mismatches 0**. The small change has two line insertions
(a blank separator and one README line), no explicit reads, and deps 794.

This is a **local native rebuild of exact Mochi source 882**, obtained with
`mochi workspace new land-profile-882 --base 882`, not the deployed box ELF.
`env LEAN_NUM_THREADS=6 nice lake build mochid replancheck` passed 876 jobs;
the 602-file source manifest remained unchanged. The binary SHA256 is
`764430441828b7bcc1e87739ccc6eb02c193b760cb56d6a32fdb139e3d512880`. The publication workspace separately
refreshed 876 → 884 → 887 through Mochi; no source files were copied between
workspaces. That last refresh changed only three peer board records.

The data is the same private production prefix 794 used to reproduce the
1,200s source 804 land in [the gap investigation](C27-R-land-gap.md). All
four arms start from a fresh copy of exactly the same objects/log and use
the same binary. The big request is the corrected plain-land reconstruction
of 795, deps 793, 1,523 files and 450 explicit reads; small uses 1,513 files at
head 794. Original facts, policy and import metadata were not retained;
these controls leave them absent and use now 1729. They measure this
controlled historical workload on current code, not a production-concurrency
sample or a guarantee for every possible large/stale landing.

The clock forces the full HTTP response before stopping. Journal plan_ms
includes the actual child planner, full guarded Plan and encoding; boot is
separate. Peak RSS is the maximum of one process, never the sum of shared
fork pages, and includes the loaded reference state. The maximum
4.851 GiB is not an under 1 GiB claim. Every private daemon/process group was stopped
and reaped by the harness.

Reproduction uses the existing `ReplanCheck.capture` A request, converts
only its JSON flag with the new `fixture.py json-land` mode, then runs
big/small/small/big via `replay.py --pool 1`. The native daemon accepts the
converted request; an independent conversion produces exactly the same
bytes, with the entire InputB untouched. Commands and details are in
[the harness README](../tools/diag/c27-land-gap/README.md).

No Lean, core, shell or TCB source changed in this stage, so no old statement
or specification changed and no equality proof is needed. Native 882 build,
four complete RPCs, exact repeat/store comparisons, no_sorry_text 0,
TCB 74/92 and board validation pass. This stage does not claim another run
of the four broader integration suites; no shipping code changed.

Full timings, receipts, source/request/store hashes and per-process CPU/RSS
are in [the machine-readable evidence](C27-R-land-882-evidence.json).
