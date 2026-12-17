# Prefix head views, final head 1689

`headws` now uses `--base head --view`. The complete prefix equality chain and all three daemon selectors recognise wsView. Original Base functions, theorem statements and Spec definitions remain unchanged; all 55 audited obligations use only the standard axioms.

Final warm A/B on aws-dev, one daemon, default limits, stamped tables reused, a 1,677-landing production clone with 3,725 files; view requested first:

| | First s | Second s |
| --- | ---: | ---: |
| View | 17.553 | 18.002 |
| Head | 17.399 | 18.097 |

Mean view/head ratio 1.002. Parent peak **680,804 kB**. **11,179 checks, mismatches 0**; every user-file byte, executable bit and symlink target agrees, and objects/log hashes remain unchanged across every request. Both views used wsFootAttempt. This is a larger copy and a different machine from the handoff's 1,175-landing/3-second box case.

At fresh head1689: complete module/native/default build, all55 standard-axiom obligations, original10534statements/173Specunchanged, five integration suites, loaded/mapped actual headws, deploy/install, text0, TCB and board pass. Initial13runtime suites and snapshotU loaded/mapped also pass. Final mandatory fuzzer: **15 passed, two registered expected failures, zero unexpected**, real Cove seed. The new refresh-mode allowlist row is normalised to the required basename without changing its bug or expected-failure rule.

Deploy this landing's daemon with the switched helper; the lead must confirm that a box statement-check run adds no merge-heads change to mochi log. Fast eligibility retains the original single-frontier guard and all other fallbacks; tiny multi-head file/mode/no-append tests pass, but large multi-head latency is not claimed. No mode default changes. Cold no-cache boot still has a separate existing 2.96 GB flat-producer peak, tracked as C31-G7-flat-cold-peak; no clean-cache <1GB claim.

The earlier1680 cold/warm evidence and assumptions follow; the JSON labels each comparison's implementation head.

# Prefix head views (C31-G7-head-view)

`headws` now asks for `--base head --view`. Loaded, mapped and local prefix routes recognise `wsView`; the complete equality chain reaches `planOn`, including its `batch = none` conclusion. Existing Base functions and every existing theorem statement remain unchanged. Marker-aware functions recover the old functions at `Marker.ofBase`.

Measured on aws-dev, protocol 4, implementation at head 1680, with a read-only production clone at 1677 (3,725 files). Each pair uses one daemon, default limits, `--footprint --hot --plan-pool 1`; view is requested first. This is a larger copy and a different machine from the handoff's 1,175-landing/3-second box case.

| Setup | Boot s | View s (two runs) | Head s (two runs) | Parent peak kB | Mismatches |
| --- | ---: | ---: | ---: | ---: | ---: |
| No persisted caches | 34.883 | 18.354, 19.203 | 19.812, 19.705 | 2,955,344 | 0 |
| Stamped caches reused | 14.530 | 20.911, 20.363 | 20.312, 19.806 | 683,476 | 0 |

Every user-file byte, executable bit and symlink target agrees across the four checkouts: 11,179 checks per production case, mismatches 0. Objects/log SHA-256s remain identical across **every** request, including the first view; the original seed remains untouched. Both views are logged as answered by `wsFootAttempt`. Warm view/head mean ratio is 1.029.

The 55 audited obligations use only propext, Classical.choice and Quot.sound. The original 10,534 theorem statements and all 173 Spec definitions are unchanged (`meaning_exact: true`). Existing assumptions remain st.Inv, reader agreement, TabIFor, valid key metadata and canonical saved rows. Both old saved-row flat/canonical equalities were explicitly audited.

All modules (including ExitsKnown), native mochi/mochid/mogi/leanfacts and default build pass; 13 initial runtime suites and five fresh-head suites pass; loaded/mapped head-view tests exercise the actual headws helper, modes and refusal markers; snapshotU, deploy/install, text 0, TCB and board pass. Mandatory fuzzer: 13 passed, one registered expected failure, zero unexpected, using the real small Cove seed. The rename regression now seeds modes through native Mochi operations and retains every assertion; no Git was invoked. The install test captures its host install/mv commands rather than assuming a Nix path.

Fast eligibility is still the original single-head case; other inputs retain the proved planner fallback. Tiny multi-head no-append/file/mode tests pass. Large multi-head latency is not claimed. No mode default is changed.

The clean-cache boot's 2.96 GB peak occurs in the existing flat-prefix producer before any request; it is tracked separately as C31-G7-flat-cold-peak. Warm reused-cache boot plus all requests is below 1 GB. Deploy the daemon with the switched helper; the lead's remaining box check is that a statement-check run adds no `merge heads` change to `mochi log`.

Reproduce with `sh tools/remote/viewab.sh MOCHI MOCHID SEED NEW_OUT`; add `--copy-caches` when SEED contains its stamped `.mochi/footprint` tables. The tool copies the seed and verifies store immutability, exact manifests, and the actual mapped prefix route.
