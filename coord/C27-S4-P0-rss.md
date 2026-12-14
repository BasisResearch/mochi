# Compact columns for the mapped op cache

Owner codex-s4p3; claim C27-S4-P0-rss landed957 before code changes. The
parent-memory gate is decimal1GB:976562.5kB. The matched warm953 pair met
refresh speed (36.413loaded/36.637mapped,1.0062x) but mapped parent992432kB
exceeded that bar. Loaded remains default; gates owns read routing/envelopes,
P6 stamped boot, P2 loaded flags/tree reports.

PackedIndex retains an Array of3.83million separate PackedOp records, each
holding three Nat fields. PackedColumns stores the same fields in three Nat
arrays. All values, stamps, reader fallback, unsupported positions,
out-of-range ids and duplicate-id update order are preserved. There is no
new bound or premise, and no persistent-table format or read API change.
The direct builder streams one change at a time; it does not construct the
old full record array and then convert it at runtime.

packedColumnStep_of/packedColumnFold_of/makePackedColumns_of prove exact
representation correspondence. packedColumnRead_of, packedColumnOp_of and
packedColumnStamp_of identify the old readers. compactColumnData_eq and
preparedColumnsData_eq preserve the entire original prepared result for
arbitrary RdTables and textIndex, unconditionally. The compiler equality
preparedCompactData_eq_columns selects the new implementation. All proofs
use only standard Lean axioms; original definitions/statements are unchanged.
No new TCB primitive, extern, implemented_by or axiom.

Pristine957 native binaries, public statement nodes and source hashes were
captured before editing any existing Lean file. All existing Lean files are
byte-identical except one import in Mochid; PackedColumns.lean is new.
The native root diff changes the mapped preparation call and new-module
initialization. The native loaded function bodies remain identical.

Same stopped Cove16895 store, clients reset to16894, same validated47-byte
flags table, --footprint --hot --plan-pool1; boot excluded, unchanged caps,
scratch disk floor1G. Heavy own proof/test work is finished before each run;
fleet host load is external. Parent RSS is distinct from bounded child RSS.

| Matched957 warm refresh | Control | Columns |
|---|---:|---:|
| Request seconds |33.506|30.887|
| Parent peak kB |988272|935872|
| Boot seconds |76.895|69.900|
| Workspace/store checks per arm |1275|1275|
| Mismatches |0|0|

Two additional comparisons of client stdout/stderr also match. All1271
workspace files,base,reads and unchanged objects/log match the completed
loaded checkout of16895 from the same store. This is not a full-wire-reply
differential; the complete prepared-reader equality is proved. Parent saving
52400kB (53657600bytes), with candidate parent958332928bytes, below1GB.
This is a shared-host single pair, not a statistical performance claim.

Candidate SHA256:e9981312c15644bea12dfbc0171a37f054f8c22a1749dbaa7820c04072780a71.
Frozen executable:.lake/columns-candidate/bin/mochid in ws/s4p0-snap-fresh;
control:.lake/rss-control957/bin/mochid. Raw logs retained in their cove
directories. Exact receipts are in C27-S4-P0-rss-results.json.
The same-binary original-four pair is complete:1283 checks,mismatches0,
parent4785672loaded versus911912kB mapped. Seconds loaded/mapped:
workspace-new5.088/5.081;status3.522/7.776;READMEland10.366/17.717;
post-landstatus3.176/8.232. Read routing remains with gates and P3 keeps the
land follow-up. The mapped land child peaks1551452kB, so this measured
request did not load the complete store. Speed is still above the rollout bar.

Final native1214,84standard-only capstones,no_sorry_text0,TCB74/92,
all16integration runs and36targeted refresh checks pass. Against pristine957,
8175existing theorem statements/173Spec definitions are unchanged, exactly
10theorems are added,meaning_changed0,ok=true,meaning_exact=true.
Source audit:only the new module and one existing import. No pending code
gate remains for this memory step.
This change does not make mapped the default.


## Fresh966 integration

F1562804 on the read board blocked refresh. A fresh-head965 workspace merged
both953 acceptance and960 owner progress;966 resolved it cleanly and
conflicts showed no open F. The source workspace then refreshed957->966,
retaining Gate960 shared reads and C31 admission updates. A pristine966
control (all modules plus root) and public nodes were captured separately;
the only cache-step Lean edits remain one new module and one import.

New same-binary matched original-four results,1283checks,mismatches0:
loaded5.906/3.874/13.503/4.744s; mapped4.965/7.254/21.007/8.347s.
Parent4804744->875788kB. This is merged-head integration evidence, not an
isolated attribution to columns. Loaded remains default: land and status
still exceed1.2x. P3 keeps land profiling, gates retains read routing.

Fresh966 gates all pass:84standard-only capstones,text0,TCB74/92,
8183existing theorem statements+173Spec unchanged,10added,meaning0,
ok=true/meaning_exact=true;all8hotloaded/mapped integration suites and
36targeted checks0. The original95716-run matrix remains recorded.
Fresh frozen binary SHA256:
caa75d9ef75de778b7c1e4df272856248aab2524ebefa56f86289f1a5f914657
Path:.lake/columns-rebase966/candidate/bin/mochid in this workspace.

Workspace-disk note: /tmp fresh-workspace creation hit filesystem quota122
before source files were written. The board-only fresh workspace used a
per-command1G client workspace disk floor on the project disk (3G free at
the time,~30M checkout); production/body/planner caps were unchanged. Own
completed evidence was subsequently deduplicated by verified SHA256 and
regenerable completed node dumps archived, reclaiming1.54GiB. All active
baseline nodes, logs, frozen binaries, data bytes and hashes are retained.


## Final972 validation

The last refresh received972: one Hot.BootShared import, loaded-row
optimization and Init-only StringTrim (same body); mapped request method
sources are unchanged. Native1220,84standard-only capstones,text0,TCB74/92
and current mapped-hot remote/retry/crash/limits plus36targeted checks pass.
Full966 baseline comparison:8183old statements/173Spec unchanged,
46added include upstream+10cache lemmas,meaning0/oktrue/meaning_exacttrue.
The prior9668-mode and95716-mode matrices remain recorded.

An owned-child land profile on this final binary also completes1283checks,
mismatches0; parent peak886088kB. Its timings are diagnostic, not speed-gate
numbers. First sample caught the parent; the7s and12s samples caught only
owned child47. Balanced-map work and FL.zombie/live/rank validation dominate,
with allocation/refcounting and late eqGoB8.66%; mmap4.33% in that late sample.
P3 continues the land speed work; no full-state loading in the measured land.
Final frozen binary SHA256:
4f8fcacb66b9f5e8865e16fd079961723880a1756ca8d29f810147fd138d0231.
Path:.lake/columns-head972/bin/mochid. Loaded stays default.
