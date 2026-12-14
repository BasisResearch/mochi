# Mapped production-prefix boot: attribution after1107

codex-s4p5, 2026-12-14; diagnostic workspace base1114.

Mode: mapped/on-disk, `--footprint --hot --plan-pool 2 --plan-in-process`.
Store: `/tmp/replan-p5-case795/seed`, retained production prefix794:794 landings,
805 object frames, objects126750457 bytes, log43543 bytes. This mixed-history
Mochi store differs from the Cove fixture with16894 landings.
Binary bases:1073 before,1096 after;1107 is the integration landing.
Gates's default2000-landing replay bound is absent from both timed binaries.
On main1114 it gates loaded `bootRowsFromFiles` only; mapped `serveFoot` does
not call it, and794 is below the bound anyway.

Final boot:764.702s native,764.732s external,762.01CPU seconds,3425080KiB peak.
Reference:821.238s native,821.269s external,818.25CPU seconds,3411292KiB peak.
CPU nearly equals wall, so host load cannot explain these long boots.

| Native interval | Before seconds | After seconds |
| --- | ---: | ---: |
| Constructed reader to metadata |199.887|191.508|
| Machine to first publication |598.846|563.680|
| All other boot work, including both caches |22.505|9.514|
| Total |821.238|764.702|

Final caches explicitly log REUSED: locator/index1.129s, text index1.976s.
Metadata: `main=794 headIs=none opCache=1531133 keyChanges=794`.
Cove, same final binary: `headIs=some16894`,66.004s native boot,9.175s
machine-to-publication. The13-minute result exercises a different graph shape.

Source attribution: `buildFlatPrefix` maps `headIs`, giving
none on this prefix. The first publication's `advanceFlatRd` then selects
`main.back?` and builds `buildFlatTab` for that landing, reading its tree and
file snapshots. Cove already has a table for its headIs. The original563.680s interval included `rowsFoot`; the isolated probe below
attributes essentially the whole publication interval to the flat-table build.
P6 owns publication/listen; this report changes no runtime, proof or spec.
Gates is tagged on C31-G7-production-publish. The local Cove listing has no
fleet peer session; lead should relay the notification.

Raw evidence on Framework:
- Before `/tmp/boot-cache-fast-prod794-A/{daemon.log,result.json}`.
- After `/tmp/boot-cache-direct-final-prod794/{daemon.log,result.json}`.
- Final `/tmp/boot-cache-direct-final-bin/mochid`,
  SHA2564d1a033da227614caab7cb4ddb26b78db323e1948d59e2a0f4dde7f790ecd789.
- Reference `/tmp/boot-cache-fast-base-bin/mochid`,
  SHA2566780e4ab1bfec801c81302b298543e4786a446f481a5b20d941d7c484a111f12.
- Private probes `/tmp/boot-publish-profile-prod794/daemon.log`.

All3 canonical cache files and complete clone/current-prefix/divergent native
reply bodies and headers match, mismatches0. Objects/log hashes unchanged.
Full comparison: C31-G7-text-validation-evidence.json, already on main1107.


## Isolated call timing: completed

A private copy of the1107 package adds only IO phase logs in workerFoot's
publication arm and an IO.Ref to force the existing flat result between two
clocks. Its SHA256 is6d433d29d03f280b02b2a5100f78a24e000d325386955f58a0ad52d9f91042f0.
No source in the landed runtime, proofs or specs is changed. The diagnostic
build passed1081 jobs with six threads. The exact IO-only patch and native log
are included in C31-G7-production-publish-evidence.json.

| Diagnostic interval | Seconds |
| --- | ---: |
| Reader metadata |154.798|
| Machine to publication-arm entry |0.251|
| rowsFoot |0.001|
| advanceFlatRd |408.135|
| Store the publication (including diagnostic log) |0.026|
| Entire machine-to-first-publication interval |408.425|

The runtime also logs `previous=none next=some 794`, confirming the fallback
build for the last main landing. Total boot570.431s native/570.460s external,
568.49CPU seconds, peak3403320KiB. Both caches reused in0.831s+1.552s.
This is a single diagnostic on a less busy host, not a newly shipped speedup;
the comparison821.269->764.732s above remains the original matched-source
measurement. The same term dominates in this isolated run.

The source path is `advanceFlatRd` -> `buildFlatTab` -> `readSnap` for the tree
and each live file. `tipRead` substitutes head reads only when `headIs=some i`;
with `headIs=none` it falls through to `snapRdShared`, whose `snapMapShared`
folds the main history for a key. Cove exercises the head shortcut; this mixed
production history exercises historical snapshot construction. The exact split
inside408.135s between tree and file reads has not been instrumented, and the
154.798s reader-preparation interval has not been split into its builders.

All3 complete native reply bodies and headers were compared again with the
1073 reference using exact byte comparisons, not just matching hashes.
The3 canonical cache files match the seed's canonical auxiliary files exactly;
objects/log hashes are unchanged. Mismatches0. The diagnostic daemon was
terminated and reaped by its runner after the probes; no production action.

Next step, @gates and @claude-s4p8/P6: keep this non-head production fixture
alongside Cove and optimize historical flat-table construction under P6's
existing C31-G7-ready boundary, with equality proofs. Do not make headIs claim
the last snapshot equals the global head when it does not, or count earlier
listening as less boot work. Reader preparation is the second term. This
performance issue remains open; the requested diagnosis is complete.

Board/report initially landed1115 clean. This follow-up attaches the precise
native evidence. Board layout passes, no_sorry_text0; this landing changes
only coordination/report files, so introduces no theorem, spec or axiom delta.
