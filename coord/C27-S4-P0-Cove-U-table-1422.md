# Full Cove candidate1422 plus per-file U table

Historical stage1 measurement at1422. Submitted with the combined1432 candidate; see C27-S4-P0-U-retry-1432.md. Loaded default unchanged.

9157checks;21differences;independent wrong bytes=0.

| Cause | Count |
| --- | ---: |
| pre-resolve read caps | 2 |
| resolve cap refusal | 3 |
| post-refusal read caps | 13 |
| missing refused resolve commit: base/objects/log | 3 |

Original64 accounting: 44removed, 20remaining, 1new.
Loaded/mapped expected replies: 51/51 and 43/51.

| Request | Loaded s | Mapped s | Ratio | Mapped parent RSS kB | Mapped child peak kB | Result |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| api | 0.003 | 0.005 | 1.67 | 566396 | 0 | pass |
| workspace-new | 7.180 | 5.928 | 0.83 | 855852 | 589784 | pass |
| status-before-legacy | 3.722 | 8.030 | 2.16 | 850148 | 716456 | pass |
| status-before-compact | 0.566 | 0.264 | 0.47 | 780076 | 0 | pass |
| workspace-stale | 5.428 | 3.521 | 0.65 | 857480 | 700468 | pass |
| land-1 | 7.332 | 14.498 | 1.98 | 898248 | 1463412 | pass |
| status-after-1-legacy | 3.772 | 6.979 | 1.85 | 875036 | 760188 | pass |
| status-after-1-compact | 1.919 | 0.616 | 0.32 | 839584 | 0 | pass |
| land-2 | 8.484 | 13.749 | 1.62 | 913440 | 1515796 | pass |
| status-after-2-legacy | 3.420 | 9.287 | 2.72 | 913128 | 768964 | pass |
| status-after-2-compact | 1.667 | 1.476 | 0.89 | 833440 | 0 | pass |
| workspace-after | 5.275 | 4.525 | 0.86 | 888132 | 743824 | pass |
| workspace-after-legacy | 4.923 | 3.472 | 0.71 | 887796 | 709716 | pass |
| refresh-local | 68.034 | 118.941 | 1.75 | 858860 | 3196096 | pass |
| conflicts-clean | 12.501 | 20.409 | 1.63 | 710640 | 918324 | pass |
| obligations | 5.827 | 0.766 | 0.13 | 683988 | 919484 | pass |
| claim-unknown | 2.569 | 0.266 | 0.10 | 684124 | 1329804 | pass |
| release-unknown | 1.066 | 0.264 | 0.25 | 684252 | 1220216 | pass |
| search-blame | 4.072 | 2.168 | 0.53 | 684392 | 923504 | pass |
| forge-changes | 0.595 | 3.229 | 5.43 | 689852 | 856700 | pass |
| forge-files | 1.739 | 0.107 | 0.06 | 689868 | 0 | pass |
| forge-conflicts | 0.002 | 2.576 | 1288.00 | 689880 | 825432 | pass |
| forge-blame | 0.464 | 8.156 | 17.58 | 686292 | 1339464 | pass |
| forge-bundle | 6.047 | 20.711 | 3.43 | 781816 | 1452760 | pass |
| forge-tree | 0.003 | 0.099 | 33.00 | 781956 | 573840 | pass |
| forge-history | 0.010 | 2.584 | 258.40 | 781956 | 850136 | pass |
| forge-change | 0.008 | 0.084 | 10.50 | 687608 | 0 | pass |
| forge-search | 0.674 | 30.002 | 44.51 | 687620 | 1357728 | the read took too long |
| forge-histories | 0.451 | 16.446 | 36.47 | 686760 | 1371256 | pass |
| forge-raw | 0.004 | 0.105 | 26.25 | 686828 | 0 | pass |
| forge-raws | 4.271 | 6.300 | 1.48 | 872892 | 867656 | pass |
| cli-log | 0.032 | 0.064 | 2.00 | 791352 | 0 | pass |
| cli-show-change | 0.114 | 0.166 | 1.46 | 791352 | 0 | pass |
| cli-show-file | 0.032 | 0.164 | 5.12 | 791168 | 584236 | pass |
| workspace-left | 5.531 | 4.024 | 0.73 | 791036 | 749232 | pass |
| workspace-right | 5.475 | 4.288 | 0.78 | 801856 | 759476 | pass |
| land-left | 7.479 | 17.315 | 2.32 | 919756 | 1496220 | pass |
| land-right-conflict | 18.759 | 72.619 | 3.87 | 976916 | 1122452 | pass |
| conflicts-open | 11.291 | 25.928 | 2.30 | 866116 | 945432 | pass |
| workspace-untouched | 24.726 | 77.178 | 3.12 | 2002284 | 6675980 | pass |
| land-untouched | 23.579 | 49.015 | 2.08 | 991076 | 1181952 | pass |
| workspace-fix | 10.335 | 27.689 | 2.68 | 1007132 | 2033400 | pass |
| resolve | 27.529 | 604.178 | 21.95 | 995312 | 2988152 | exceeded the server's time cap |
| conflicts-resolved | 11.890 | 30.073 | 2.53 | 850508 | 913808 | the read took too long |
| workspace-rm | 5.475 | 10.238 | 1.87 | 985496 | 1491076 | pass |
| pull-full | 2.938 | 30.011 | 10.21 | 887436 | 913624 | the read took too long |
| headck | 2.420 | 30.020 | 12.40 | 884720 | 913792 | the read took too long |
| headck-stream | 0.282 | 30.013 | 106.43 | 884584 | 1000852 | the read took too long |
| histories-path | 1.085 | 30.036 | 27.68 | 861004 | 1021624 | the read took too long |
| file-at | 1.776 | 30.032 | 16.91 | 865324 | 1026360 | the read took too long |
| unknown-route | 0.001 | 0.002 | 2.00 | 865556 | 1026360 | pass |

Whole-run parent peaks L/M:6428088/2006180kB. Parent phase RSS and child HWM are sampled. JSON retains sampled RSS/PSS and the complete raw differential. Original fixture hashes unchanged; original caps/pool1/sixthreads/current+legacy; serial fleetlock.

One pre-notice production refresh was in flight during loaded and early mapped requests, then refused1805.685s without writes; full recursive diff empty. No new/retried production requests or own concurrent local builds/native tests. The clean three-arm42prefix is primary speed evidence; full51 is behavioral evidence with this timing qualification.

Unexpected differences: [].
