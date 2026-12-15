# Historical flat prefix kept through publication

A mapped daemon used to write `flat-parent` only at boot. Each later landing
invalidated its exact-store stamp, so a deployment rebuilt every historical
file. The daemon now persists complete, incrementally advanced historical rows
before publishing each successful store update. A matching base is retained
without reading file graphs or rewriting either cache file. An older stamped
immutable prefix can also advance after an offline append. The existing v2
payload/stamp format and the historical `main.back?` view are unchanged.

`FlatBootReuse.build_eq` and `advance_eq` identify the complete ordered rows
with the original `flatRowsAt`/`flatSavedAt` builder. `canonical_extend` proves
that both positive and negative historical rows survive successful append.
`saved_ok` and `Shell.FlatBoot.table_ok` supply the original consumer invariant.
They compose the already-landed `buildFlatSavedDeltaKeys_eq` producer; no old
pure definition, theorem statement, or spec is changed. All six new theorem
audits use only propext, Classical.choice and Quot.sound.

The premises are the existing successful load, state invariant, reader/key
agreement and canonical saved-row certificate. That certificate remains the
existing FlatStore writer/loader boundary. Runtime checks bind the store byte
prefix, framed stamp, payload hash/codec and historical base identity; they do
not assert hash injectivity or prove arbitrary resealed payloads canonical.
Missing or damaged proposals rebuild. The writer replaces payload first and
stamp last; a failed write is logged and a mixed pair is rejected next boot.
An unchanged main base needs no rewrite. Publication stays before the existing
atomic snapshot publication and acknowledgement.

The production copy has 1,447 landings, 154,410,522 object bytes and 79,458 log bytes.
A genuine causal append makes 1,448 landings, editing the highest-writer positive
file (`docs/TCB.md`, 84 writers, 3,448 live lines). Source-base 1447 control and candidate
run serially in ABBA order on fresh private reflinks. Only each copy's own file
pages receive POSIX_FADV_DONTNEED; no global cache flush. Both shared heavy-test
locks are held. Times are the daemon's own boot clock; peaks are its VmHWM at
ready, before the reply comparisons.

| Cold-copy run | Boot s | Flat phase s | Peak RSS GiB |
| --- | ---: | ---: | ---: |
| old-A1 | 51.007 | 36.532 | 2.667 |
| new-B1 | 16.062 | 1.005 | 0.722 |
| new-after-deploy | 13.059 | 0.492 | 0.728 |
| new-B2 | 13.792 | 0.622 | 0.692 |
| old-A2 | 35.829 | 22.957 | 2.795 |

Median paired boot is 43.418 → 14.927 s. The cold redeploy-style exact-cache boot is
13.059 s. Both incremental runs and the exact hit are below 20 s. The first-time
control cache-prime boot is 44.454 s and is excluded from the paired comparison;
this is a persisted-cache/deploy result, not a promise that deleting every
footprint table costs under 20 s. Host-load variation is recorded in the evidence.

All 20 complete successful HTTP responses (files, raw README, change 1, changes)
match status, headers and body bytes. Seed and per-copy raw objects/log hashes
are unchanged; mismatches 0. Startup records `reused`, `advanced`, or
`rebuilt: <reason>` with a flat-cache phase time.

Gates: build plus default build PASS; all 9,968 old theorems and 173 spec definitions
have exact unchanged meanings (all four change lists empty); no_sorry_text 0;
unchanged 94 TCB entries; 11 loaded/mapped runtime suites; 54 native differential cases
plus a genuine negative-row case; 8 publication/restart/offline-append/damage
cases; full footprint-reuse and negative-file status regressions; board check.
Mandatory fuzz: 7 passed, 1 still failing as expected (C27-R-textgate-scope), 0 failed.
No deployed or live production store was modified by the measurement.

Exact binaries, proofs, commands, phases, hashes, replies and gate logs are in
[C31-G7-flat-boot-evidence.json](C31-G7-flat-boot-evidence.json). Candidate SHA256:
`d9df01d08afdea7e4eda3f395868dd5e3b4d0e91fb3dd36bcede5c62c95e0058`, 13,783,904 bytes.
