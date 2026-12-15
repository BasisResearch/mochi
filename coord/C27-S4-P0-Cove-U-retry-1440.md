# Full Cove head1440 integration with snapshotU retry tables

Implementation1439 and clean closure1446 landed. Frozen validated head1440 binaries. Daemon loaded default unchanged.

9157checks;19differences;independent wrong bytes=0.

| Cause | Count |
| --- | ---: |
| resolve cap refusal | 3 |
| post-refusal read caps | 13 |
| missing refused resolve commit: base/objects/log | 3 |

Original64 accounting: 46removed, 18remaining, 1new.
Loaded/mapped expected replies: 51/51 and 44/51.

| Request | Loaded s | Mapped s | Ratio | Mapped parent RSS kB | Mapped child peak kB | Result |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| api | 0.002 | 0.002 | 1.00 | 564020 | 0 | pass |
| workspace-new | 5.926 | 3.520 | 0.59 | 894916 | 678000 | pass |
| status-before-legacy | 3.070 | 5.831 | 1.90 | 894916 | 763276 | pass |
| status-before-compact | 0.114 | 0.064 | 0.56 | 824760 | 0 | pass |
| workspace-stale | 4.624 | 2.269 | 0.49 | 896636 | 656228 | pass |
| land-1 | 6.878 | 6.377 | 0.93 | 923084 | 818384 | pass |
| status-after-1-legacy | 3.470 | 6.476 | 1.87 | 917420 | 780368 | pass |
| status-after-1-compact | 1.617 | 0.565 | 0.35 | 884636 | 0 | pass |
| land-2 | 8.430 | 7.478 | 0.89 | 940068 | 846236 | pass |
| status-after-2-legacy | 3.422 | 7.229 | 2.11 | 923176 | 793156 | pass |
| status-after-2-compact | 1.567 | 0.615 | 0.39 | 886280 | 0 | pass |
| workspace-after | 5.274 | 2.319 | 0.44 | 944280 | 745332 | pass |
| workspace-after-legacy | 4.221 | 2.218 | 0.53 | 960528 | 756652 | pass |
| refresh-local | 47.715 | 60.034 | 1.26 | 961296 | 3260716 | pass |
| conflicts-clean | 13.996 | 16.999 | 1.21 | 863872 | 969576 | pass |
| obligations | 7.127 | 0.214 | 0.03 | 714320 | 926560 | pass |
| claim-unknown | 2.218 | 0.214 | 0.10 | 714436 | 874068 | pass |
| release-unknown | 1.316 | 0.214 | 0.16 | 714436 | 798740 | pass |
| search-blame | 5.776 | 1.717 | 0.30 | 714448 | 910180 | pass |
| forge-changes | 0.566 | 1.953 | 3.45 | 720932 | 900992 | pass |
| forge-files | 1.703 | 0.079 | 0.05 | 720944 | 0 | pass |
| forge-conflicts | 0.002 | 1.734 | 867.00 | 720944 | 886476 | pass |
| forge-blame | 0.416 | 4.613 | 11.09 | 717296 | 1363672 | pass |
| forge-bundle | 8.206 | 12.785 | 1.56 | 812644 | 1483516 | pass |
| forge-tree | 0.003 | 0.076 | 25.33 | 812836 | 0 | pass |
| forge-history | 0.016 | 1.940 | 121.25 | 812848 | 866500 | pass |
| forge-change | 0.008 | 0.049 | 6.12 | 718456 | 0 | pass |
| forge-search | 0.672 | 25.015 | 37.22 | 718520 | 1405656 | pass |
| forge-histories | 0.464 | 2.229 | 4.80 | 719408 | 905780 | pass |
| forge-raw | 0.004 | 0.076 | 19.00 | 719548 | 501120 | pass |
| forge-raws | 4.320 | 3.448 | 0.80 | 824452 | 962132 | pass |
| cli-log | 0.064 | 0.032 | 0.50 | 824452 | 0 | pass |
| cli-show-change | 0.114 | 0.114 | 1.00 | 824516 | 0 | pass |
| cli-show-file | 0.032 | 0.114 | 3.56 | 824580 | 0 | pass |
| workspace-left | 5.425 | 2.468 | 0.45 | 857412 | 788788 | pass |
| workspace-right | 5.024 | 2.318 | 0.46 | 858568 | 776500 | pass |
| land-left | 7.281 | 6.525 | 0.90 | 937740 | 844624 | pass |
| land-right-conflict | 20.555 | 67.700 | 3.29 | 1000624 | 1241212 | pass |
| conflicts-open | 15.642 | 25.423 | 1.63 | 890492 | 986460 | pass |
| workspace-untouched | 34.083 | 70.262 | 2.06 | 2017256 | 6686904 | pass |
| land-untouched | 31.423 | 33.882 | 1.08 | 1040588 | 1271424 | pass |
| workspace-fix | 10.545 | 23.010 | 2.18 | 1022304 | 2085332 | pass |
| resolve | 42.351 | 603.328 | 14.25 | 1018972 | 3030396 | exceeded the server's time cap |
| conflicts-resolved | 13.840 | 30.078 | 2.17 | 786792 | 927568 | the read took too long |
| workspace-rm | 7.429 | 10.185 | 1.37 | 939848 | 1578116 | pass |
| pull-full | 2.716 | 30.010 | 11.05 | 843880 | 927580 | the read took too long |
| headck | 2.407 | 30.032 | 12.48 | 811848 | 927580 | the read took too long |
| headck-stream | 0.257 | 30.011 | 116.77 | 1306348 | 1705808 | the read took too long |
| histories-path | 1.045 | 30.031 | 28.74 | 1099960 | 1070020 | the read took too long |
| file-at | 1.670 | 30.030 | 17.98 | 1100744 | 1070020 | the read took too long |
| unknown-route | 0.003 | 0.003 | 1.00 | 1101392 | 1070020 | pass |

Whole-run parent peaks L/M:6421516/2018876kB. Parent phase RSS and child HWM are sampled. JSON retains sampled RSS/PSS and the complete raw differential. Original fixture hashes unchanged; original caps/pool1/sixthreads/current+legacy; serial fleetlock.

No own builds, native tests or production requests ran concurrently with either measured mode. This is the complete51-request serial same-binary comparison on immutable Cove inputs, using the original caps, pool1, six Lean threads and current/legacy clients under the fleet lock. All fresh-head1440 gates,23 standard-axiom proofs, exact source/native hashes and the full statement/spec/meaning check passed before this pair.

Unexpected differences: [].
