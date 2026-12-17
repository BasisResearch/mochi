# P5 independent moved-base refresh verification

All six actual HTTP cases have **mismatches0**. The table-only candidate does
**not** improve this fixture's refresh time. These measurements predate P6b's
later workspace-hint filter in RefreshResult.lean and do not assess that cut.

The split was posted in1753/1755: P6b owns the refresh implementation and its
larger1668-store matrix; P5 independently checks the frozen1421 case. No shared
P6b source was edited. A private1748 copy received only the frozen new
RefreshFlatPlan.lean (SHA176d6513eb06a34c79a861cca29d06de8876f9ea72c7aff9a65c87947be93e9b),
its import, one flag and one planner call. All1748 deadline changes remain.

Same binaries, immutable frozen1421 production fixture, copied root flags table,
pool1,300000ms initial cap,16384MiB private-child cap,boot-rows-max0; phase probes
disabled. Both shared test locks held; arms serial. Every workspace starts at
actual1420 and finishes1421. fx-local adds the identical README marker in each
arm; fx-clean has no local edit. This crosses a real landing that changes40 paths
and adds33 files, rather than measuring an already-current workspace. OS page
caches were not flushed. A single pass is reported, not a stable median.

| Arm | Case | Plan s | Server s | Client wall s |
|---|---|---:|---:|---:|
| loaded | fx-clean | 28.653 | 28.712 | 30.867 |
| loaded | fx-local | 38.402 | 38.614 | 40.321 |
| mapped-control | fx-clean | 231.124 | 231.160 | 232.126 |
| mapped-control | fx-local | 223.609 | 223.640 | 224.708 |
| mapped-flat | fx-clean | 234.715 | 234.758 | 236.047 |
| mapped-flat | fx-local | 227.588 | 227.628 | 228.974 |

The new route's wall ratios to loaded are7.65x(clean) and5.68x(edited), so this is
not a performance-gate pass. Need determine which clean-view branch is entered
before assigning a dominant term. P6b is already editing the workspace-hint scan;
P5 will not duplicate it. Source review also leaves preview checkout/conflict
scans as candidates; that is inference, not a measured attribution.

All replies match as JSON values. Before/after filesystem manifests match
exactly across arms, including bytes, paths, modes and symlinks. The resulting
workspace has3318 entries,3176 files. Workspace base,reads,modes,start metadata
match; the local marker survives. Objects/log are byte-identical to the seed in
every arm. All four audit rows match after removing onlyts. Seed objects/log/
flags hashes are unchanged. Both mapped refresh arms log rows=true,prov=true.

| Whole-arm peak | Parent GiB | Child HWM GiB | Child private GiB |
|---|---:|---:|---:|
| loaded | 6.862 | 6.755 | 1.480 |
| mapped-control | 2.460 | 8.036 | 7.780 |
| mapped-flat | 2.640 | 7.769 | 7.497 |

These peaks include boot and workspace setup; they are not per-refresh or
simultaneous aggregate memory. Native timers and the existing sampler are used.
Loaded boot155.205s, mapped-control43.241s, mapped-flat42.815s on these private
raw-file copies. These are not production-boot measurements.

Build: nice lake build mochi mochid,6threads,PASS1689. All984 existing Mochi
modules remain byte-identical; the only runtime diff is the import/flag/call.
no_sorry_text0. All13 printed new RefreshFlat proofs use propext,Classical.choice,
Quot.sound, with the existing reader/cache/table-validity contracts; no new
axiom or spec change. This is independent verification of a frozen WIP snapshot,
not a claim that P6b's full later candidate has passed all landing gates.

Full local evidence: .worker/p5-refresh-validation (replay.py,per-arm logs,
manifests,replies,summary.json,artifact-check.json,build.log,preflight.json).
Companion JSON records SHA receipts and all timing/peak fields. The concurrency
timeline at1748 is separately landed in1755; it reports the remaining initial-plan
FIFO gap honestly. This report adds no Lean/C runtime code.
