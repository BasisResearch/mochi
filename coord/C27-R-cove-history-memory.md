# Cove21-file landing: missing project hot-plan flag

The exact116,669-byte patch at base123 reproduces `path=history cand=capped-memory`
on a private copy with the3222MiB child cap. The shipped `mochid-project` launcher
omits `--hot`; `mochid.service` includes it. Earlier Cove command matrices explicitly
passed `--hot`, so they did not cover the deployed project launcher.

An observed native trace reaches `runAOnFKU`, completes `snapOnU`, then enters
`reportDataOn -> storeOfF`. The child hits its cap before `storeOfF` returns. This
expands every compact change and materialises per-line causal-past lists for the
reference engine replay, including untouched import history. This is history-size
work for a21-file patch, not117KB of ordinary new payload. The whole byte-list
workspace is also retained by the cold caller. Raising the child cap does not
address that representation cost. The separate local cold-land work remains open.

| Private replay | Full CLI wall | Child private peak | Child RSS peak | Concurrent daemon-group PSS peak | Result |
|---|---:|---:|---:|---:|---|
| Original project setting, no hot |21.73s|3220.5MiB|3615.8MiB|4046.0MiB|refused,base123 unchanged|
| Same binary, explicit hot |3.42s|592.7MiB|981.2MiB|1427.9MiB|cleanchange124|
| Modified actual project launcher |2.12s|502.6MiB|898.2MiB|1338.1MiB|cleanchange124|

Peaks are100ms sampled lower bounds. Only private scratch stores were written.
Fixtureobjects/log SHA and complete request receipts are in the adjacent evidence
JSON. The same native binaries were used throughout; rebuild at sourcehead1523
produced the identical daemon SHA. The new launcher was executed directly, with a
test-only adapter changing only the private token-file path. A fresh checkout of
change124 has1301files and matches the patched workspace byte for byte: mismatches0.

## Fix and existing proof boundary

The launcher adds `--hot` for `NAME=cove` only. Unknown registered stores keep the
original argument list, covered by a permanent regression. This is the existing
provenance decision C27-G, not a checker purporting to prove provenance from bytes.
The new123-change hosted Cove store was imported with proved `mogi import --mochi`
(coord/C27-R-cove-import.md); `Git.HistoryL.importWindow_twinL` preserves Twin.
Under the existing no-collision assumptions, import followed only by Mochi commands
is the recorded provenance condition. The old runtime store-order/unique-ID gate
and its history fallback remain in force.

`VerifiedProject.gated_eq_history` proves complete `planOnG true` and
`planOnG false` equality for every request, given the existing SnapOK, Twin,
NoCollisionF and NoCollisionR premises. `report_eq_history` records exact report
equality under the existing Twin/load premises. Both use only propext,
Classical.choice and Quot.sound. No existing Lean source or Spec definition changed;
no new algorithm, CSIMP rule, axiom, foreign primitive or provenance assumption.
The configured production planner retains all its existing refinement premises.

Native/default builds pass; no_sorry_text0; four integrations pass; regression
runner8passed,1knownexpected(C27-R-textgate-scope),0unexpected. The new launcher
regression checks Cove's hot flag and exact unchanged unknown-project arguments.

## Deployment

Deploy the updated `tools/site/mochid/mochid-project` through the normal install
and restart `mochid-project@cove` so its ready line says hot paths on. No binary
algorithm change is needed. The approved read-only box capture failed SSH255
(publickey denied), so the installed arguments/journal were not independently
read and the production9.7GB high-water mark was not remeasured. Do not retry the
production Cove landing until the lead deploys; this worker made no Cove write.
