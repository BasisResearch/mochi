# Directly wired rank and delta-chain replay

The daemon still called the class-cache replay: later compiler substitutions
had not reached its entry points. The rank/chain pure equalities and explicit
native tests in1249/1271 remain valid, as do their raw mismatch-free copy
observations. Their small daemon timing differences cannot be attributed to
rank or chain reuse. Step3/4 reports and evidence now carry that correction.
The explicitly invoked flat-table producer1255 is unaffected.

New direct equalities bind `loadRowsAncB`, `loadRowsTreeB` and
`loadRowsSharedB` to the new replay. The compiled callers now name it, and an
actual-daemon A/B test demonstrates it executing. No old definition or
theorem statement changes. `loadRowsGrowthB_shared_eq`,
`loadRowsGrowthB_anc_eq` and the three `*_eq_growth_direct` theorems identify
the original entry functions on every input byte sequence, including errors.

A positive chain memo now keeps its source snapshot, candidate order and
Boolean. Exact candidate/incoming/vertex checks and a checked dead-edge
extension allow a hit to skip old live-rank scans. The extension replays only
the appended ops and checks the actual dead set against its result; an
unchanged dead set is cheaper still. `step_dead_incl`, `apply_dead_incl` and
`deadGrows_sound` require no Env or store-health hypothesis. `chainF_growth`
uses the resulting live-sublist proof. Misses use the batch checker.

`growthRead_eq`, `cleanCachedGrowth_eq` and `loadRowsGrowthB_eq` preserve the
entire previous rank/class/order result and complete loader output. Graph
and memo self-invariants are established internally from empty caches; no
new unchecked runtime premise is introduced. All printed proof dependencies
are standard: propext, Classical.choice and Quot.sound. No new trusted I/O,
stamp, table format, external binding or replay bound is introduced.

At source base1273: native1359/default621 pass; all9170 old theorems and173
spec definitions have exact unchanged meanings, no approved exceptions;
no_sorry_text0; unchanged own TCB (baseline93entries/112files); all eleven
loaded/mapped runtime suites and26255 native differential cases pass.

The behavioral seed uses the ordinary codec to encode20,000 inserted lines
and1,000 one-parent deletions (1001 landings). Actual daemon first-use flags,
ABBA: control7897/7821ms, candidate195/142ms (median7.859->0.1685s,
46.6x). The boot-row pair is8673->136ms; complete boot8.750->0.252s.
All six complete replies, headers, saved flags and raw-store hashes match.
The first-use candidate peak is100176KiB, control99632KiB; boot peaks67216
and66240KiB. This measures the combined directly wired rank/delta-chain
pipeline, not an isolated attribution to one cache. `DeleteSeed.lean`,
`delete-seed.py` and `measure.py` make the check reproducible.

Representative whole-copy ABBA results (fresh private stores, loaded mode):

| Store | Replay/flags median, control -> candidate | Peak daemon VmHWM, control -> candidate |
| --- | --- | --- |
| Production1151, certified boot replay |38.1015->38.019s|5788348->5820428KiB|
| Cove16894, first-use flags |150.831->151.174s|9689288->9714196KiB|

These representative timings show no material aggregate gain. Production
complete boot medians are41.493->41.181s; Cove complete request medians
162.353->164.255s. The first Cove control boot was74.849s versus51.030s
on its repeat, so no whole-boot gain is attributed to this change. All eight
complete replies/headers/flags and raw-store hashes match, mismatches0.
Both shared heavy-test locks covered each serial full-copy batch and were
released. The measurements use the loaded oracle; no mapped memory bound is
claimed. Fresh insertions still batch rank and chain work, so the overall
incremental flattening task remains active.

Tested candidate: /tmp/flat-p5-growth1273-bin/mochid,
SHA2561719018cb88d92b31deb4f20535613061e5285ecf236c0ecceb06135c4376e57.
Same-base control: /tmp/flat-p5-growth-base1273-bin/mochid,
SHA256afa3b74e76588a7642994da6551d0cb4ba9f82f89047d37afaabae24157f7369.
The companion evidence JSON retains run parameters, source fingerprints and
all gate/artifact locations. Live production was untouched.
