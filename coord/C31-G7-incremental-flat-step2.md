# Incremental historical line classification, second step

This step carries each file's live and zombie classifications across appended
operations during flags replay. It preserves the complete old loader result,
including malformed-input errors. Serial order remains the cache from 1198;
ranking and chain checks still run against the current graph. The overall
incremental-flattenability task remains active.

`LinesClass.lean` proves pointwise live/bad invariants and incoming-target
coverage. The target index stores outgoing edges and exceptional incoming
edges; an ordinary incoming edge's creator is its implicit target. This
optimization retains coverage for arbitrary keys and malformed graphs.
`LinesClassBatch.lean` replays the delta and collects affected vertices in a
set, then classifies each affected vertex once. Reclassifying after each
individual operation was quadratic for bulk inserts sharing a context and
is excluded from this change.

`LinesGraphCache.lean` accepts the carried classifier only after exact equality
checks of the vertex, incoming-edge and dead-edge fields on which the
classification depends. A rejected/non-prefix cache takes the old reader.
Saved graphs are the actual current graph, not an unchecked reconstructed
proposal. `cleanCached2_eq` identifies both the Boolean and the entire saved
serial-order memo with `cleanCached`, requiring no validity assumption about
the caller's order memo. The graph invariant is independent of the operation
environment, so overwrites cannot silently invalidate cached classifications.

`BootFlatClasses.lean` carries that invariant through every replay step.
`bootClassesStep_eq`, `bootClassesLinear_eq` and `loadRowsClassesB_eq` identify
the complete projected replay state and the complete byte-level loader with
the prior functions. The final equation holds for both ancestor modes and
all object/log byte arrays, including errors. Compiler simplification routes
the old loader aliases through these equal functions before the boot seed
is compiled; the existing boot-seed proof is unchanged.

The proofs use only `propext`, `Classical.choice` and `Quot.sound`. Cache
invariants are established internally from the empty replay; there is no new
store-health, canonical-prefix, hash-injectivity or historical-consistency
premise. The ancestor loader keeps its pre-existing reference-agreement
boundary. No old spec/definition/theorem statement is changed, and no new
trusted code is introduced.

The final pair uses base1228 in both arms. Frozen candidate:
`/tmp/flat-incremental-final1228-bin/mochid`, SHA256
`7133fb03f10665de3f7fba7ab86cd3a6ad809fbba436f26543a685ec14a62bab`.
The baseline SHA256 is
`f6ecfa506c993c729fbdbe6abd59b77c9d017eef5a4be8207ab26d4ae940481a`.
Both arms use loaded mode for this certifying replay measurement.

| Store / measurement | Baseline | Candidate |
| --- | ---: | ---: |
| Cove 16,894, first-use flags | 148.701 s | 122.552 s |
| Cove, complete conflicts response | 159.586 s | 132.946 s |
| Production 1,151, certifying boot, ABBA median | 37.834 s | 34.502 s |
| Cove, daemon peak | 9,518,964 KiB | 9,694,540 KiB |
| Production, maximum of two boot/response peaks | 5,704,632 KiB | 5,793,352 KiB |

The memory trade is +171.5 MiB on Cove and +86.6 MiB on production.
These large loaded oracle-process peaks are not a claim about the mapped
daemon's sub-1GB target. Production boot samples are 37.485/38.182 s for
the baseline and 34.203/34.801 s for the candidate. Cove is one full pair;
all runs are serial on fresh reflinks under both fleet test locks. The
production seed is the full actual 1,151-landing history, including the
nonlinear head, rather than the old 794-landing prefix. It is not a new
snapshot of production at1228. No live production process/store is changed.

Every complete response body and header list, every saved flags file, and
all raw object/log hashes match within each store group: mismatches 0.
The production response is 55,786 bytes; Cove is 49 bytes. The native
classifier differential checks 26,255 schedules/cases, mismatches 0,
including malformed lookups, rewrites and deliberately corrupt graphs.
Final native/client/facts build passes (1,254 jobs, six threads), as does
the normal library build. The elaborated statement gate protects 8,888 old
theorems and 173 spec definitions: unchanged, exact meanings, no approvals
or changed fingerprints. `no_sorry_text` is 0. TCB check is 91 entries/110
files, unchanged by this patch. All eleven loaded/mapped remote, retry,
limits, crash, nonlinear flat-boot, mapped-selector, refresh-row (36 cases)
and read-after-land (18 cases) suites pass.

Runtime suites run serially. Four shell fixtures use temporary copies that
change only the repository root and reserve an ephemeral port, avoiding
shared PID-namespace port collisions. Their assertions and original files
are unchanged; Python fixtures are unchanged. Every changed fixture line
and original source hash is retained in the evidence. Large copy/oracle
runs remain serialized under both fleet memory locks. Native binary size
is 12,853,928 bytes versus 12,745,272 at baseline.
See `coord/C31-G7-incremental-flat-step2-evidence.json`.

Rejected local alternatives are retained in private diagnostics: rebuilding
classification after every operation; storing both ordinary edge targets;
and suppressing the graph cache on the first serial-cache visit. None is
included in the final implementation or counted as its performance evidence.

Gates owns the separately persisted head-tree table and its new tree-input
helpers beside `buildFlatTab`. This change edits neither that definition nor
HeadRead, HeadCompact, FlatPrefix, advanceFlatRd, Shell/FootRead or Mochid.
The stamp/headIs answer and ownership split landed separately as clean1228.
