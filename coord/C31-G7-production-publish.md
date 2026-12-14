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

Source attribution, pending probes: `buildFlatPrefix` maps `headIs`, giving
none on this prefix. The first publication's `advanceFlatRd` then selects
`main.back?` and builds `buildFlatTab` for that landing, reading its tree and
file snapshots. Cove already has a table for its headIs. The measured563.680s
still includes `rowsFoot`; private IO phase probes are separating the two.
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
