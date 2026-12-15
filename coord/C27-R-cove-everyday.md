# Cove everyday command costs after 1448

Refresh was the only common command over five seconds. This change cuts its snapshot and file checks with unconditional equality proofs. A private Cove copy at source head 1461 (123 changes, 1,295 files) gives an isolated, serialized ABBA replay of 8.609 → 6.626 seconds (23.0% less wall time). Individual control runs: 8.652, 8.566 s; candidate: 6.638, 6.613 s. Both arms use the same head, compiler, seed, encoded request and daemon policy. All four complete replies are identical; refresh appends no store bytes.

The end-to-end seven-command client matrix follows. Three samples per command except clone (one). These runs shared the host with other work and part of the statement audit; variation in unchanged commands is not a patch benefit. The final ABBA above ran after this worker’s audit and runtime gates completed.

| Command | Before → after wall seconds (median) | Client peak MiB, before → after | Daemon group peak PSS MiB, before → after |
|---|---:|---:|---:|
| refresh | 17.157 → 10.948 | 98.0 → 98.0 | 3843.2 → 3646.5 |
| land-small | 1.818 → 1.769 | 97.9 → 98.0 | 1686.5 → 1697.9 |
| workspace-new | 0.967 → 1.370 | 227.9 → 227.9 | 976.3 → 977.6 |
| clone | 1.218 → 1.267 | 377.4 → 377.6 | 862.6 → 862.7 |
| status | 0.064 → 0.064 | 127.8 → 127.9 | 976.1 → 976.9 |
| log | 0.016 → 0.016 | 13.9 → 13.9 | 976.1 → 976.9 |
| show | 0.016 → 0.016 | 13.9 → 13.8 | 976.1 → 976.9 |

Client peaks are GNU time maximum RSS. Daemon peaks sum sampled PSS across this private parent and its planning child, avoiding double-counted fork RSS; 100 ms samples are lower bounds. Boot is excluded. Policy: `--hot --no-mapped --plan-pool 1 --land-mem-mb 3222`, six Lean threads. This is the explicit loaded-mode measurement, not a mapped-daemon result. No production Cove write was issued.

The initial native trace ranked snapshot construction (4.44 s task CPU), base/head content comparison (2.83 s), request list conversion (2.54 s), the two initial conflict-presence scans (2.79 s together), a later guard presence scan (0.94 s), head conflict paths (0.45 s), sync actions (0.30 s), and recreated paths (0.03 s). Parent scopes are inclusive and are not added to these terms.

`RefreshSnapshotArray` adapts the existing list workspace once at the snapshot boundary and reuses `snapOnB`; the old store continuation and recovery fallback are retained. `RefreshFilesArray` compares byte-array lines while preserving the original first-path lookup and changed-path order, and uses the existing proved presence-only base checks. Its new full refresh wrapper is equal to the previous complete action list. Existing definitions and theorem statements are untouched; the only old source edits are two import lines. The normal byte-array landing implementation stays as before.

The new equality proofs are `refreshWorkspaceA_toW`, `refreshSnapA_eq`, `landStoreOnKA_eq`, `landStoreOnK_eq_array`, `RefreshFilesArray.sameLines_eq`, `RefreshFilesArray.same_eq`, `RefreshFilesArray.lookup_eq`, `RefreshFilesArray.changed_eq`, and `refreshOnFIKRows_eq_arrays`. Every theorem is unconditional over its displayed inputs. Only `propext`, `Classical.choice` and `Quot.sound` occur; no new assumption or trusted entry is introduced. Generated C confirms the shipping refresh caller reaches the new wrapper and array snapshot, with no call to the old refresh wrapper.

Validation: native/default builds PASS; full meaning-exact audit preserves 9,972 prior theorems and 173 spec definitions (baseline 1448); the head-1461 source bridge separately checks all 890 existing Lean files byte-for-byte, allowing only those two import lines. Native snapshot and changed-file comparisons: 2,016 cases, mismatches 0, including missing text, tree/file conflicts, duplicate paths, invalid workspaces and missing snapshots. Four ordinary and four hot integrations PASS. Fuzzer regressions: 7 passed, 1 known expected textgate issue, 0 failed. `no_sorry_text: 0`.

All client response hashes and canonical objects/log bytes match. All 7,773 user-file images and all base markers match; only private remote URLs and remote-specific status-cache metadata differ. Every refresh has a complete backup and recursive diff, with the uncommitted edit explicitly retained.

Refresh still exceeds five seconds. The next work is the remaining checkout rendering and guard scan; the other six everyday commands are already under the target in this local matrix. No claim is made that this landing completes the fleet’s five-second goal.

Reproduction and native checks: [tools/diag/c27-cove-everyday](../tools/diag/c27-cove-everyday/README.md). Structured evidence: [C27-R-cove-everyday-evidence.json](C27-R-cove-everyday-evidence.json). Local raw journals, requests, samples, binaries and gates: `.worker/c27-cove-everyday/`.

Implementation landed as 1466. Two peer proof moves produced a stale-read flag; after a complete backup and recursive diff, refresh reached head1467 with every own source file identical. Native/default builds, nine standard-axiom checks, 2,016 native cases, the fuzzer gate and all eight integrations passed again. Both rebuilt native binaries are byte-identical to the measured head1461 binaries. The follow-up resolves L1466 from that refreshed base and edits no Lean source.

The next peer proof landing1468 narrowed claim/release exclusions. A second full backup/recursive diff refreshed to1470, again retaining every own file; the nine proofs and all gates passed again, and the rebuilt binaries still match the measured binaries exactly. The resolution explicitly rereads both stale witness paths, verified equal to their current remote contents.
