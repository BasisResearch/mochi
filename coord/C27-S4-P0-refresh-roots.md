# Rejected request-local root reuse for refresh

Owner codex-s4p3; native base1338. No production activation.

| Refresh prefix | Seconds | Parent HWM kB | Worker HWM kB |
|---|---:|---:|---:|
| Loaded | 29.174 | 4907588 | 7180220 |
| Mapped control | 68.822 | 998484 | 3187256 |
| Mapped candidate | 72.220 | 1005740 | 3205732 |

The candidate wrapped only refresh's pinned snapshot with P7's already proved `resolveSharedRootStore`. Three equalities are retained as a diagnostic in `tools/diag/c27-refresh-roots/Check.lean`: `refreshRootSnapshot_eq`, `planRefreshRoots_eq`, and `planRefreshRoots_sound`. They retain `RelF2`, `InvSnap`, valid key prefix and (for soundness) valid flat table assumptions, with only the standard three axioms. Every old definition and statement is preserved.

The native experiment replays the first14 full-harness requests, including both landings, legacy/current statuses, and preservation of the local addition across refresh. Loaded/candidate use the same binaries:5173checks, mismatches0. Control/candidate have5173checks with exactly one intentional difference, binary hashes; every reply, workspace byte and store byte agrees. Original fixture hashes unchanged, original caps/pool1/six threads, serial lock. This is a prefix experiment, not the full51-request matrix.

All1499 native/default build jobs and13 runtime suites, text0/TCB/board/reuse/P7/U/flat/refresh regressions passed for the candidate. The necessary presentation-independent test repairs landed separately in1345. The candidate is slightly slower, so its production import, call and module have been removed. Its source/binaries/raw receipts remain private under `.lake/refresh-roots-head1338-after` and `.lake/refresh-prefix1338` for review; the diagnostic proof is reproducible from main after landing.

Next: profile the actual live refresh stages. The last full matrix remains1324:9157checks19mismatches; no independent wrong bytes; loaded remains default. Gates's v2 flat-cache stamp is now present at1338, settling the old schema ambiguity. The separate old `flatSavedData_roundtrip` statement-compatibility issue remains an owner handoff.

Fresh1354 landing validation:1543 native/default jobs pass; diagnostic explicitly rechecked after dependency rebuild with all three standard axiom closures; autoImplicit disabled and namespaces qualified; text0/TCB94-114/board pass. API1319 remains wired; no rejected-wrapper import/call is present.
