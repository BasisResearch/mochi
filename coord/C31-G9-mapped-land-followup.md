# Mapped land: shared tree expansions

Owner: codex-s4p5. Workspace: `mapped-write-p5`, baseline 1572.

`Foot/LandTreeMemo.lean` builds one request-local map of delayed tree expansions.
The head and historical snapshot folds use that same map. Previously the head
used cached tree IDs, but the historical fold rebuilt the expanded operations,
including their large ordered `past` lists. The final1553 diagnostic observed
about 2.4 GiB RSS after head setup and another 2.1 GiB during the base-tree read.
GDB per-key stops inflate the trace's timing; untraced copy runs supply the
performance evidence.

The memo is a `Thunk (HashMap Nat (Thunk (Array Tree.Op)))`. It is constructed
once in `reader`. This matters: a curried `Nat -> Array Tree.Op` producer with
ordinary `let` bindings compiled into rebuilding its map at each call. That
draft was corrected before native measurement; generated C verifies the thunk
is shared by both readers. This preserves complete operation records and their
order without comparing or aliasing different roots by ID.

`ops_eq`, `lookup_eq`, `head_eq`, `own_eq`, `step_eq` and `table_eq` identify the
memo and the new folds with the old ones. `reader_eq`, `snapshot_eq`, `plan_eq`
and `plan_sound` preserve the complete original reader and guarded plan. The
reader/planner use the existing successful-load, state-invariant, reader-
agreement, key-cache-validity and flat-table contracts. There is no new cache
health, linear-history or root-identity assumption. Missing changes, non-tree
paths and fallback lookups keep the original behavior. No existing theorem
statement or spec definition changes; only standard axioms are used.

The daemon change is one import and the land planner callee in `planFoot`.
P6 retains `Hot/ItemsC`, `Foot/RefreshResult` and its refresh read-set indexing.
P3 retains parent publication and transport. Non-land requests use the same
planner as before.

`Foot/LandTextCache.lean` adds a positive text-answer cache shared by the land
phases. It retains at most 8M pointer slots and 64 MiB of payload, and prefetches
only IDs in the supplied flat table. Missing, negative, out-of-range and
over-budget entries keep the original text reader. `read_eq` and `reader_eq`
are unconditional for arbitrary readers and flat tables; `plan_eq` preserves
the preceding planner without a new premise. `plan_sound` reuses its existing
guarded-machine contract. Cache construction stays in the child behind a thunk.

The native old/new reader probe covers 4,822 checks with zero mismatches,
including parallel/conflicted/empty trees, changed declarations, missing
changes, empty/populated metadata caches, text misses, bounded-index misses and
a full payload budget. The production-copy comparison
uses immutable frozen1421, fresh stores, pool1 and unchanged caps, serialized
under both fleet measurement locks. It records simultaneous aggregate RSS/PSS,
child HWM, end-to-end wall and daemon planning time. Measurements and final
gate receipts will be recorded below before landing.

Baseline1572's mandatory regressions had three gate failures before this fix:
the fixed cross-project regression remained allowlisted; the workspace-holder
restart fixture addressed the same store through a new URL without the explicit
override now required by ProjectGuard; and the cgroup regression could not
reach the user scope bus from the restricted tool environment. The first two
fixture repairs preserve all assertions. The cgroup test must run with access
to its own user scope; a failure to start is never a passing regression. That
fixture also now waits for its two clients explicitly: an unqualified `wait`
included the persistent systemd wrapper, preventing a surviving daemon from
ever reaching the positive assertion. The assertions and cgroup cap stay intact.

The intermediate tree-sharing-only comparison passed all byte checks and cut
child peak to 2.93 GiB, but its median was 1.276x loaded. It is retained as an
intermediate result and does not establish the timing target.


Final untraced comparison, base1572, exact frozen1421 (1,421 landings, 3,176 files):

| Mode | Median land, s | Child HWM, GiB | Simultaneous aggregate RSS, GiB | Aggregate PSS, GiB |
| --- | ---: | ---: | ---: | ---: |
| Loaded, same new ELF | 12.66 | 6.31 | 12.51 | 7.23 |
| Mapped, before | 19.43 | 4.94 | 5.54 | 5.21 |
| Mapped, after | 14.50 | 3.01 | 3.61 | 3.26 |

Mapped/loaded median ratio is **1.1447**, below 1.2. After/loaded each have
four timed lands; the before arm has two. All samples are retained: mapped
12.640, 12.692, 16.302, 20.473 s; loaded 11.038, 12.039, 13.290, 14.396 s.
These are end-to-end client times. The intermediate and final arms ran at
different times on the shared machine; they are not a separate causal timing
claim for the text cache alone. Aggregate peaks measure parent and child at
the same instant, rather than summing historical process high-water marks.

**Validation:** 12,779 same-binary loaded/mapped checks, zero mismatches, for
both mapped arms and the reverse loaded arm. Before/after has 12,778 functional
checks with zero mismatches, plus one expected raw binary-identity difference.
Flat-parent and its v2 stamp are literally byte-identical; the seed is unchanged.
Native readers: 4,822 checks, zero mismatches. All 18 new proof reports use only
standard axioms. All 884 prior core source files are byte-identical; 10,215
existing theorem statements and 173 spec definitions are unchanged, with exact
meaning. Full/default build, 11 runtime suites, publication/negative tests,
mandatory regressions, no_sorry_text0, TCB and board gates pass. The mandatory
suite has 9 passing regressions and 2 documented existing expected failures:
C27-R-cove-concurrent-oom and C27-R-textgate-scope. Their allowances and the
4GiB cgroup cap were not broadened. The concurrent-OOM finding remains open.

Exact tested daemon: `/tmp/mapped-land-cost-p5-text-candidate/bin/mochid`,
SHA256 `df746eeeafaed18016ef2192d8c500436e99b0e9f28990ee204ce083f040a7ac`.
The full structured receipt is `coord/C31-G9-mapped-land-followup-evidence.json`.
No deployment or default-selector change is part of this landing.
