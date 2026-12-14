# Cove after live-table, status-route and boot-cache integration

Change 1012 is landed and clean. This serial pair uses its frozen daemon
(binary ec09091d), the current client and pinned f782 client, `--hot
--plan-pool 1`, and independent fresh copies of Cove 16894. Eleven requests
exercise two deliveries and later checkouts. No own build or profiler ran
alongside requests. Loaded remains the default.

| Request | Loaded s | Mapped s | Ratio |
|---|---:|---:|---:|
| workspace-new current | 8.330 | 6.920 | 0.831 |
| status legacy | 4.339 | 7.945 | 1.831 |
| status compact | 0.080 | 0.316 | 3.950 |
| README land current | 15.431 | 13.336 | 0.864 |
| post-first-land status legacy | 5.914 | 7.948 | 1.344 |
| post-first-land status compact | 3.698 | 0.797 | 0.216 |
| second README land legacy | 15.651 | 15.368 | 0.982 |
| post-second-land status legacy | 5.704 | 10.294 | 1.805 |
| post-second-land status compact | 2.850 | 2.162 | 0.759 |
| workspace-new current after both | 7.820 | 5.578 | 0.713 |
| workspace-new legacy after both | 6.429 | 5.077 | 0.790 |

Parent peak: 4,875,460 -> 994,636 kB. Mapped is 1,018,507,264 bytes,
18,507,264 bytes above the decimal 1 GB bar. Both land rows and both later
checkout rows meet the speed bar. The legacy status rows and initial compact
status wall time do not; the latter is 316 ms wall but 9 ms in the mapped
server's journal. Those speed rows remain with gates. P3 owns parent
retention and integration.

All replies, user files, base/read markers and object/log bytes match. There
are 3,850 canonical checks, mismatches 0. The raw comparison reported two
status-basis files: they embed their different loopback URLs by design
(StatusRefs.cacheC). Each URL was decoded and checked against its actual
server port, then every remaining encoded byte compared exactly. Both
canonical basis dictionaries and the post-land tip overlay match. The raw
diagnostics remain in the results JSON; no source-content bytes are ignored.

The excess peak appears at the second land, while two ~31 MB canonical
bases remain cached in the parent. Default decision: P3 will retain one
basis across requests and pin any needed previous dictionary for a request
before a cache miss can replace it. This preserves reference decoding while
releasing obsolete bases before the next land. The existing dictionary
agreement contract and basisTab_eq prove cached values canonical; the pure
retention helpers will prove lookup and reference-plan equality. Gates
keeps status planner/transport performance; P6/P5 keep boot formats. No
mapped-default change until speed and memory both pass.
