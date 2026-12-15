# Hosted Cove dogfood: common commands

Owner: codex-s4p2. Board: `C27-R-cove-dogfood`. Measured source: head 1421. Final source: normal clean remote checkout of main 1444, workspace `s4p2-cove-dogfood-final1441`.

Refresh was the slowest common command. Sharing one live-file enumeration cuts its repeated tree work from 15.773 s to 0.030642 s. The full CLI matrix observed 44.575 s to 17.111 s median; an alternating fresh-daemon replay provides the more conservative matched result: 28.174 s to 17.793 s median (37% lower wall time). Clone's independent post-append byte-list expansion was also removed: 29.816 s to 2.774 s locally, client maxRSS 2991.3 MiB to 349.7 MiB.

## End-to-end private-copy matrix

Each cell is before → after. Wall seconds are medians of 3 successful invocations, except full clone (1). Memory cells are the maximum observed per-command peak over those invocations, in MiB. Client is GNU time native maxRSS. Daemon is the 100 ms sampled sum of PSS for only the owned parent and children, excluding client; it is a lower bound on instantaneous peak. Fork-shared RSS is never summed. Parent RSS and child private peaks accompany all rows in the evidence JSON.

| Command | Wall seconds | Client maxRSS MiB | Daemon PSS MiB |
|---|---:|---:|---:|
| clone | 29.816 → 2.774 | 2991.3 → 349.7 | 857.2 → 844.4 |
| workspace-new | 2.726 → 1.776 | 210.9 → 220.3 | 951.6 → 955.3 |
| status | 0.317 → 1.268 | 122.5 → 117.3 | 941.9 → 948.6 |
| land-small | 4.179 → 3.024 | 95.8 → 85.2 | 1636.3 → 1580.1 |
| refresh | 44.575 → 17.111 | 83.9 → 80.9 | 3787.7 → 3776.7 |
| log | 0.022 → 0.035 | 13.6 → 13.5 | 844.9 → 831.2 |
| show | 0.035 → 0.034 | 13.5 → 13.6 | 844.9 → 831.2 |

Status retained cold/warm variation: before [1.370, 0.269, 0.317] s and after [1.320, 1.268, 0.316] s; its fast warm control is unchanged. No improvement is claimed for the unmodified commands. Shared-host CPU/memory pressure varied materially, so the single full-matrix reduction is an observation rather than a promised production latency. The alternating refresh controls independently establish the gain. Refresh private-child peak is essentially unchanged (2676.5→2679.9 MiB), below the unchanged 3222 MiB cap; this fix removes CPU work, not those resident file views.

## Fixture and workload

The fixture comes from a full clone of `https://mochi.kirancodes.me/cove`: 123 changes, 1295 files, 47931139 object bytes and 6642 log bytes. The immutable source objects SHA256 is 2424e85e1de0c50a8f371c7197bf6af809059f061381d3b3df6e12ee7c242e58; log SHA256 45087faf061d9e8fb72effe4412c861d7aba35481ad13e32049cedf0049fedc5. All workspace creations, lands, statuses and refreshes run only against private loopback daemon copies. Production Cove receives no landing or workspace mutation.

The daemon uses the ordinary loaded selector with verified hot paths, 6 Lean threads, pool 1 and the same 3222 MiB child cap. This is a documented private configuration; no production deployment flags or production daemon peak are asserted. Boot is measured separately and excluded from CLI wall times. Bare clone is the current full-history store clone; workspace new separately checks out its1295 files.

Three tiny edits append a line to the same existing README path, with a workspace status immediately after every land. Three workspaces created on change 123 refresh over these edits while retaining an independent uncommitted addition. Every refresh, including the deliberately refused request-capture setup, is bracketed by cp -a and a complete diff -r. The assertion checks both the preserved local edit and the advanced README bytes. All 7773 user files in the six final workspaces, their base markers, both clone store files and the final canonical objects/log agree literally across arms:zero mismatches.

The read-only hosted observations were full clone 27.403 s before (head 1412 client) and 4.829 s after (head 1421 plus this patch), log median 0.365 s and show median 0.363 s after. Hosted clone's client peak after is 371728 KiB. Hosted daemon memory was not sampled: the daemon columns above are the instrumented private copy. Both hosted clones reproduce the same source store. The same-source head 1421 private matrix is the controlled before/after comparison.

## Cause, implementation and proof

`recreated` in Agent/Cli enumerates `(liveKeys newTops)` inside the filterMap over every base live file. The compiler therefore repeatedly flattens the same tree and repeats its reachability/list-membership work. The exact refresh profile assigns 15.773 s to that function, versus 6.353 s to snapshot, 3.903 s to InputB conversion, 3.533 s to the two initial undecided checks, 1.976 s to changedCachesH, 1.374 s to reportAfterK, 0.564 s to headConflictPaths and 0.311 s to syncActs. These are nonnested measurements except for reportAfterK including hotRep; uninstrumented rendering, state cleanup, wrapper checks and transport account for the remaining total. Raw detailed traces remain in `.worker/c27-cove-dogfood/refresh-detail`.

`Impl/Agent/RecreatedShared.lean` binds the new tree enumeration once, outside that loop. recreatedShared_eq is an unconditional definitional equality to the original for arbitrary operation lists. recreated_eq_shared installs it before Hot/RefreshOpen compiles. The original definition, theorem statements, first matching path, duplicates, ordering, missing paths, lenient conflicted-tree behavior and lost-edit safety rule remain intact. Generated C confirms exactly two liveKeys calls in the shared entry (one per tree), and no such call in its file loop. The shipping refresh caller invokes recreatedShared. The corresponding native phase now takes 0.030642 s.

Full clone spent 20.619 s after its WAL commit in the preliminary 24.772 s client trace, including 9.947 s before entering appendedIs to convert BatchB and 10.672 s inside it. That code re-decodes a certified canonical byte-array batch into byte lists and materializes another list for the mapped tail. Shell/AppendCheckB uses the already accepted framed arrays with the existing Mmap.eqAt accessor. tailIsB_eq and appendedIsB_eq prove equality of the complete IO checks, including missing/short/extra tails and exception paths. BatchB's existing canonicality certificates identify those arrays with exactly the old frames; no additional premise, trust or hash assumption is introduced. Only Main.pull selects this adapter; old checks, lock verification, WAL, rejection and rollback remain.

All four lemmas use standard axioms only; no new assumptions, existing statement or spec definition changes. Native filesystem controls cover 417 cases, zero mismatches, including a nonexistent file, empty arrays, short/extra/corrupt tails, differing offsets, very large offsets, and independent object/log tail failures.

## Reproduction and gates

Build current native clients in spec with `nice env LEAN_NUM_THREADS=6 lake build mochi mochid`. Run `bench.py --bin BIN --fixture FULL_CLONE --out NEW_OUT`; it always creates a private store and cleans up only its own daemon process group. `capture_refresh.py` extracts a request from an untouched backup into a deliberately refusing private recorder. `check_calls.py WORKSPACE` checks generated shipping C. For the mapped tail controls, build `append_check` in this diagnostic directory after the native build, then run it with a new scratch directory. The frozen before/after artifacts and full raw outputs are under `.worker/c27-cove-dogfood/`; the portable summary is `coord/C27-R-cove-dogfood-evidence.json`.

Measured-source gates (head 1421) passed: full native/default builds; unchanged 9878 theorem statements and 173 spec definitions, exact meanings; all 4 new lemmas use only propext/Quot.sound; no_sorry_text 0; TCB 94 entries/115 files; board check; remote/retry/limits/daemon-crash integration and all 4 hot variants; pull-race regression; mandatory fuzzer 6 passed, 1 known expected failure (C27-R-textgate-scope), 0 failed. Post-proof native images are bit-identical to the measured candidate images. The first statement-gate attempt refused a control cache whose metadata had been shared with the candidate; metadata was isolated and the complete unchanged-statements comparison then passed. All evidence and the refused setup log are retained.



## Final source and publication

The staged work was transferred to a normal remote workspace created at head 1432, then to a clean-head workspace at 1444 because the refresh guard refuses edits carried on a conflicted base. Only the four reviewed production Lean changes and ten owned new diagnostic/report paths were applied; peer changes were preserved. Remote workspace status confirms exactly two changed paths, twelve additions and no removals. Workspace base markers and file identities were never edited by hand.

Changes 1430/1431 by itemsc independently landed the same `recreated` enumeration hoist during the write freeze. Both inherited conflict sides execute the same body and differ only in one comment. The explicit shared-entry equality and compiled-caller audit remain, but **no additional refresh speedup over deployed 1432 is claimed**. The additional runtime improvement in this landing is the clone tail-check adapter. All timing and memory comparisons above retain their stated head-1421 baseline. This task does not rewrite `Agent/Cli.lean`.

Every attempted refresh had a full `cp -a` backup and complete `diff -r` afterward. The source refresh after writes reopened was refused by the inherited comment conflict F1355546; its full diff is zero and all fourteen protected hashes are unchanged. The fresh head checkout avoids resolving anything from the older workspace. Earlier optional local-source status/show attempts that timed out are retained separately in the evidence; none is a Cove benchmark sample or counted as a gate pass.

At head1432, the complete fresh native/default, unchanged9878-statement/173-definition, standard-axiom, text0, TCB,417native controls,4integration+4hot+pull-race and mandatory fuzzer(6pass,1known expected,0fail) checks all passed. The incoming1444 source was reviewed: existing Mochi modules differ only in the Cli comment and an additive umbrella import; the other changes add guarded workspace creation and bounded planning/conflicts adapters in Main/Mochid. All old spec files and all existing theorem-source bodies remain untouched. The final checkout is being rebuilt and checked before its landing.

Final head-1444 validation passed: native/default builds, all four standard-axiom audits, no_sorry_text 0, TCB, generated-C routing, 417 native controls with zero mismatches, four normal and four hot integrations, pull-race, and the mandatory regression suite (7 passed, 1 known expected failure, 0 failed). The full unchanged-statements audit at1432 checked9878 theorems and173 spec definitions with exact meanings; its reuse at1444 is backed by a checked source bridge (all old Mochi module bodies retained literally except one comment, plus an additive umbrella import). Both source review and fresh kernel builds preserve the four equality obligations. No production Cove writes were made.
