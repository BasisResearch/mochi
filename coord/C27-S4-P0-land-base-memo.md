# Broad native landing base cache: held (1386)

P0 measured existing P7 `memoSnapshotRoot` after the exact old `keyLandSnapshot` and `requestStore` preparations. New `LandBaseMemo.store_eq`, `snapshot_eq`, `plan_eq` are unconditional (Std3 only), kernel checked. Generated Mochid C calls the candidate. No P5/P7 algorithm changed. The candidate is **not activated for landing**: retain only the separately measured refresh-report optimization in this step. Loaded stays default.

Original-Cove42-request live prefix through snapshotU and checkout, serial six-thread/pool1/original caps, current+legacy, immutable fixture hashes checked:

| arm | U wall s | U worker CPU s | U worker peak kB | parent peak kB |
| --- | ---: | ---: | ---: | ---: |
| loaded candidate | 31.586 | 28.49 | 5526528 | 6442836 |
| mapped report-only control | 96.952 | 83.17 | 1198556 | 2008312 |
| mapped broad base cache | 63.803 | 53.41 | 1933652 | 1964548 |

U improves34.2% wall /35.8% sampled worker CPU, but retains an extra735096kB in the worker (61.3%). The conflicting landing has no end-to-end improvement:71.672->72.632s. Default decision: hold this broad cache and measure a tree-root-only variant next; retaining all historical file graphs is too costly. This is an experiment, not a deployable performance claim.

All42 landing/checkouts complete and the disjoint snapshotU file survives. The candidate arm has one unrelated forge-raws HTTP503 `the read took too long`; report-only control and loaded pass42/42. Same-binary comparison:10399 checks,2 differences, both forge-raws/result and forge-raws/out cap responses. **No independent wrong bytes**, exact workspace and durable store. AB adds only the intentional binary-hash difference. P5 C31-G8 owns the forge materialization route; no owner module edits here.

Private raw evidence `.lake/land-base-prefix1386/pair.json`; broad frozen binaries `.lake/land-base-head1386-after/bin`; kernel proof source archived alongside those binaries. Parent workspace-new jump and worker6.7GB belong to the existing gates/P5 cache/read handoffs. This prefix is not full51 green; full1324 still has19 resolve/cap-dependent differences.
