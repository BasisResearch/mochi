At source head 1569 with the staged row and key sharing, the unchanged Cove harness passes all 51 requests in both modes: **9,157 checks, mismatches 0**. The same frozen native binaries serve both modes. The original fixture hashes are unchanged. Six Lean threads, one planning child, the original caps and both current and legacy clients are retained. Own builds, tests and production requests were idle during the pair.

The mapped parent peak falls from **2,018,876 to 924,248 kB**, below the 976,562 kB budget by 52,314 kB. The loaded parent peaks at 6,393,896 kB. U takes 25.079 s mapped versus 25.770 s loaded (0.973x).

The whole harness takes 536.513 s mapped versus 397.222 s loaded. This is 1.35x overall: the table retains the slower legacy, refresh, multihead, resolve and special-read rows. The default remains loaded. No default switch is included.

The largest measured holders were native reply byte lists, a forced full-store stamp, cold historical graphs, the two buffers for a 278 MB pull, and 3,830,039 key-cache line-ID cells (91,920,936 structural bytes). New equality-proved functions keep replies packed, fold the exact incremental stamp, run historical producers in children, stream the exact pull in 1 MiB pieces, reference unchanged flat rows, and retain compressed key ranges in the parent. The full key-cache interface expands in children.

The 104 printed task equality reports use only propext, Classical.choice and Quot.sound. Existing theorem statements and meanings are exact, with all 173 protected spec definitions unchanged; 882 existing Mochi source files are byte-identical. Full namespace/default/native builds, thirteen runtime suites, focused snapshotU/table/flat/reuse/refresh/P7 tests, 24 pull boundary checks, text-token 0 and TCB checks pass. Store invariants, reader agreement, key-cache validity, canonical saved rows and the existing mapping/lock/fork/runtime/TCP contracts remain the assumptions; no new FFI or axioms are added.

Original 19 differences, all fixed: resolve/result; resolve/out; resolve/err; conflicts-resolved/result; conflicts-resolved/out; conflicts-resolved/err; pull-full/result; pull-full/out; headck/result; headck/out; headck-stream/result; headck-stream/out; histories-path/result; histories-path/out; file-at/result; file-at/out; fix/.mochi/base; store/objects; store/log. Remaining cap, causal and wrong-byte differences: none.

| Request | Client | Loaded s | Mapped s | Ratio | Mapped parent HWM kB |
| --- | --- | ---: | ---: | ---: | ---: |
| api | current | 0.007 | 0.004 | 0.571 | 794,536 |
| workspace-new | current | 9.637 | 3.320 | 0.345 | 794,536 |
| status-before-legacy | legacy-f782 | 3.322 | 6.328 | 1.905 | 794,536 |
| status-before-compact | current | 0.114 | 0.064 | 0.561 | 794,536 |
| workspace-stale | current | 8.733 | 2.871 | 0.329 | 794,536 |
| land-1 | current | 7.079 | 6.829 | 0.965 | 806,284 |
| status-after-1-legacy | legacy-f782 | 4.327 | 6.427 | 1.485 | 804,560 |
| status-after-1-compact | current | 1.717 | 0.565 | 0.329 | 804,560 |
| land-2 | legacy-f782 | 8.635 | 7.730 | 0.895 | 804,560 |
| status-after-2-legacy | legacy-f782 | 4.074 | 6.428 | 1.578 | 804,560 |
| status-after-2-compact | current | 2.068 | 0.565 | 0.273 | 804,560 |
| workspace-after | current | 8.880 | 2.970 | 0.334 | 804,560 |
| workspace-after-legacy | legacy-f782 | 5.124 | 2.319 | 0.453 | 804,560 |
| refresh-local | current | 19.962 | 53.220 | 2.666 | 804,560 |
| conflicts-clean | current | 13.443 | 15.947 | 1.186 | 804,560 |
| obligations | current | 5.779 | 0.815 | 0.141 | 804,560 |
| claim-unknown | current | 3.472 | 0.866 | 0.249 | 804,560 |
| release-unknown | current | 1.717 | 0.865 | 0.504 | 804,560 |
| search-blame | current | 5.325 | 2.268 | 0.426 | 804,560 |
| forge-changes | current | 0.598 | 2.029 | 3.393 | 804,560 |
| forge-files | current | 1.860 | 0.575 | 0.309 | 804,560 |
| forge-conflicts | current | 0.002 | 2.194 | 1097.000 | 804,560 |
| forge-blame | current | 0.422 | 5.301 | 12.562 | 804,560 |
| forge-bundle | current | 6.116 | 13.301 | 2.175 | 804,560 |
| forge-tree | current | 0.003 | 0.594 | 198.000 | 804,560 |
| forge-history | current | 0.009 | 2.436 | 270.667 | 804,560 |
| forge-change | current | 0.010 | 0.545 | 54.500 | 804,560 |
| forge-search | current | 0.722 | 26.637 | 36.893 | 804,560 |
| forge-histories | current | 0.461 | 2.787 | 6.046 | 804,560 |
| forge-raw | current | 0.007 | 0.564 | 80.571 | 804,560 |
| forge-raws | current | 3.448 | 4.010 | 1.163 | 816,024 |
| cli-log | current | 0.032 | 0.032 | 1.000 | 816,024 |
| cli-show-change | current | 0.114 | 0.615 | 5.395 | 816,024 |
| cli-show-file | current | 0.032 | 0.615 | 19.219 | 816,024 |
| workspace-left | current | 8.379 | 3.175 | 0.379 | 816,024 |
| workspace-right | current | 7.930 | 3.120 | 0.393 | 816,024 |
| land-left | current | 7.879 | 6.829 | 0.867 | 816,024 |
| land-right-conflict | current | 19.361 | 39.900 | 2.061 | 816,024 |
| conflicts-open | current | 13.345 | 23.317 | 1.747 | 816,024 |
| workspace-untouched | current | 32.281 | 58.890 | 1.824 | 816,024 |
| land-untouched | current | 25.770 | 25.079 | 0.973 | 823,780 |
| workspace-fix | current | 12.390 | 8.385 | 0.677 | 835,448 |
| resolve | current | 31.731 | 84.853 | 2.674 | 921,468 |
| conflicts-resolved | current | 14.445 | 23.159 | 1.603 | 921,404 |
| workspace-rm | current | 6.677 | 7.279 | 1.090 | 921,404 |
| pull-full | current | 3.545 | 0.179 | 0.050 | 921,404 |
| headck | current | 2.304 | 10.050 | 4.362 | 924,248 |
| headck-stream | current | 0.228 | 5.985 | 26.250 | 924,248 |
| histories-path | current | 1.151 | 2.272 | 1.974 | 924,248 |
| file-at | current | 1.639 | 1.683 | 1.027 | 924,248 |
| unknown-route | current | 0.002 | 0.005 | 2.500 | 924,248 |

Boot phase RSS and cumulative high-water mark:

| Phase | RSS kB | HWM kB |
| --- | ---: | ---: |
| checked arrays | 700,752 | 700,752 |
| located frames 16894 | 374,672 | 702,332 |
| before scan | 374,672 | 702,332 |
| after scan | 734,672 | 734,672 |
| after index | 388,624 | 734,204 |
| after writer map | 375,312 | 734,204 |
| after writer cells | 667,964 | 734,204 |
| stamped tables | 717,564 | 734,204 |
| prepared tables | 717,944 | 734,204 |
| prepared text index | 656,124 | 754,300 |
| flat stamp read | 656,316 | 753,768 |
| packed key metadata | 677,640 | 794,536 |
| constructed reader | 677,640 | 794,536 |
| reader indexes | 709,324 | 794,536 |
| daemon record | 709,324 | 794,536 |
| runtime | 680,472 | 794,536 |
| machine | 680,472 | 794,536 |
| first publish | 493,596 | 794,536 |
