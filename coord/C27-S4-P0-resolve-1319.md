# Cove resolve replay after shared admission

Source1319 (combined base1314), gates receipt1320. Cold restart on the preserved 16900 prefix, compared with pinned successful loaded1288 output. This is not a same-source timing pair or an accumulated live-frame certification.

Mapped resolve **142.026s**, successful exact reply, vs previous mapped604.296s time cap. Loaded1288 reference40.611s. Objects, log, fix base and every fix user file match the loaded oracle exactly. Original fixture and source workspace remain unchanged.

| Cause | Requests | Differences | Result |
|---|---|---:|---|
| Post-successful-resolve conflicts read cap | conflicts-resolved | 3 | client30.075s; server120.122s |
| Read clients queued behind conflicts | pull-full, headck, headck-stream, histories-path, file-at | 10 | each30.002–30.034s |
| Durable writes and user files | objects/log/base/userfiles | 0 | exact loaded oracle |

Total27 checks,13 mismatches, zero independent wrong-byte replies. Parent peak979092kB, worker4098124kB; memory and speed bars remain uncertified. No default switch.

P7 handoff: current handleFoot calls `ConflictsRd.plan D.reads rows json` directly when kept rows exist; this occurs before the generic planner. Please profile that post-resolve route on the preserved input and successful mapped output. Gates retains publication/prefix/head caches. P0 does not duplicate either implementation. Next full matrix waits for the root read cap fix; no claim that all13 failures are independently repaired.

Raw artifacts: `.lake/cove-resolve1319` in `ws/s4p0-cove-green`; input and loaded-oracle paths/hashes and frozen binary hashes are in the JSON receipt. Successful mapped store16901 is preserved there for isolated read profiling.
