# Tree-only memo experiment at1417: held

The experiment does not establish a consistent performance improvement. Neither variant is activated on main. The five unconditional Std3 equalities are kernel checked, and all1591/default targets built. No old definition or statement changed. Fresh control at1417 includes the concurrent loaded packet/land-memory fix.

Original-Cove42-request prefix, current+legacy, original caps/pool1/sixthreads, serial fleet lock; no own builds/tests/Mochi requests during the timed arms. One run per arm on a shared host.

| arm | refresh s | refresh worker CPU s | refresh worker peak kB | U s | U worker CPU s | U worker peak kB | failed reads |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| loaded-LR | 79.822 | 77.03 | 7137060 | 28.726 | 26.50 | 5512420 | none |
| mapped-control | 106.901 | 106.65 | 3200644 | 79.193 | 70.99 | 1202064 | none |
| mapped-L | 106.207 | 105.18 | 3244680 | 75.039 | 66.72 | 1210712 | forge-search |
| mapped-LR | 126.174 | 122.35 | 3313884 | 82.738 | 73.52 | 1159448 | forge-search,conflicts-open |

L retains only the historical tree root after exact old keyLandSnapshot/requestStore preparation. LR additionally caches the refresh base tree after the exact old frame. L U79.193->75.039s/CPU70.99->66.72s (+8648kB), but other landings worsen and LR uses identical landing code yet U82.738s/CPU73.52s. LR refresh106.207->126.174s/CPU105.18->122.35s, with higher peak. Unchanged negative-control requests also vary substantially, so these observations do not isolate a reliable improvement. Default hold both variants and profile the live original U planner before selecting another optimization.

Every arm preserves the disjoint U file and completes every mutation. Per comparison10399checks: samebinary loadedLR/mappedLR5 differences, all inherited forge-search/openconflicts cap replies; ABland3, ABrefresh4, ABcombined6, each adding intentional binaryhash metadata. All other replies, workspaces and durable bytes exact. **0 independent wrong-byte replies.** Immutable fixture hashes unchanged. CPU sampled200ms by own PID/starttime; final interval can be missed. No usual runtime-gate claim for held code.

Proof/source/native evidence: private `.lake/tree-root-head1417-{before,land,both}`; metrics `.lake/tree-root-prefix1417/experiment.json`. Both new source/call edits are removed from active workspace source; experimental Lean and caller archived in the both directory. Last active code fix remains1409; fullmatrix1409 still9157/24, as published1417. Loaded default remains.
