# C27-R-land-rerank: current-head big land and scheduler wait

Owner: codex-s4p2. Source head **1086**, claim **1087**, following fast flags **1082**. This is a profiling/report and diagnostic-tooling change: no Lean, daemon, pool, priority policy or specification changes.

## Result and decision

The old **10.930 s** runnable-wait term is **not reproduced at that magnitude**. The current traced callback spends **21.913 s on CPU, 3.661 s runnable but off CPU, and 0.452 s in other non-running/observer time**, for 26.027 s wall. Independent untraced nice-10 runs sample 2.859/2.748 s of child runnable wait. Normal-priority controls sample 1.362/1.521 s. All report `wait_ms=0`, generation 0, zero replans, and no cgroup CPU throttling.

The remaining wait on this copy is host CPU scheduling, partly amplified by the replay's intentional nice 10. It is not evidence of a planner-pool lock or a serial commit queue. The old 10.9-second figure came from a nice-10 GDB run on a more contended shared host, not from production. Flags work and CPU runnable wait are distinct: reducing flags computation removes real commit-lane occupancy, but does not guarantee an otherwise runnable child a core on aws-dev.

**Do not change production's pool or priority based on this experiment.** The checked-in production unit specifies CPUWeight=1000, while the fleet policy gives fleet.slice weight 20; it has no Nice=10 setting. Those are repository settings, not a fresh observation of the live unit (the previously approved root capture could not authenticate). No current production wait or deployment speedup is claimed here. The useful remaining software target is declaration row construction, about **3.00 CPU s**, followed by P4, field preparation and snapshots; the CPU cost is spread across phases.

## Same request, native image and copy

Built current head1086 with `LEAN_NUM_THREADS=6 nice lake build mochi mochid`, then froze the executable. SHA256 `9df1b3c16e5c401252d1f86703cb90a23de05868a35852d628841d3a195d8f96`. All 742 Lean sources and the frozen executable remain byte unchanged throughout the experiment.

The immutable prefix794 production archive and the reconstructed actual795/base793 workload are the same as the earlier ranking: 1,523 request files, 2,590 edits, 450 ordered reads, and no graph/facts/policy metadata. This is a reconstructed RPC, not the lost historical capture. One owned daemon/request at a time; pool1, six Lean threads, loaded/hot route; all work is on private aws-dev copies. No production replay or process change.

The untraced order is nice10 → normal0 → normal0 → nice10, with a nice10 phase trace between the first two controls. Each run records actual child nice values, every owned thread's counters, CPU cgroup ancestors, affinity, CPU/IO/memory pressure and host load. Only our processes and shared host/cgroup counters are read; no arguments, environment, tokens or unrelated process details are collected.

| Run | Nice | Plan s | HTTP s | CPU s | Runnable wait s |
| --- | ---: | ---: | ---: | ---: | ---: |
| control-nice10 | 10 | 26.046 | 29.805 | 21.230 | 2.859 |
| normal-a | 0 | 24.881 | 28.031 | 21.240 | 1.362 |
| normal-b | 0 | 26.910 | 30.457 | 22.300 | 1.521 |
| nice10-repeat | 10 | 26.770 | 30.084 | 22.240 | 2.748 |
| traced | 10 | 27.682 | 30.720 | 21.913 | 3.661 |

Untraced CPU and wait are the last sampled child values, hence **lower bounds**, not exact exit measurements. Sampling is every250ms. The trace reads precise current-thread runtime and wait at the actual callback boundaries; its CPU column covers the callback, whereas the untraced columns cover the observed child lifetime. Do not subtract these unlike scopes to manufacture an exact phase improvement. GDB wall includes stops; that run is not a production latency benchmark.

Normal priority consistently reduces the measured runnable term, by about1.36s on average, even though host load was higher in the middle controls. End-to-end plan time is still24.9–26.9s and is not consistently improved by the same amount: CPU and other non-running work also vary. This is a diagnosis of the copy's scheduling penalty, not a promised production gain or permission to raise fleet-job priority on the production box.

## Additive current phase ranking

CPU below is precise callback-thread runtime, user plus system. Every interval is counted once. Inclusive snapshot and guard helpers are not added twice. The field-reader envelope includes its native body and the interval from that body's return to entry of the undecided reader: generated `runLand` calls `lean_apply_3` for these readers consecutively. The body is only0.196 CPU/0.263 wall; the following2.03 CPU is dispatch/return work between those probes. This locates the cost without claiming it is solely field logic or solely deallocation. The first posted table left it explicit as2.04s outside the original probes; this refined table brackets it with its actual neighboring calls.

| Phase | CPU s | Wall s | Runnable wait s |
| --- | ---: | ---: | ---: |
| Declaration parsing and marker rows | 2.999 | 3.798 | 0.679 |
| P4 proof filtering | 2.354 | 2.663 | 0.299 |
| Workspace field reader (body and dispatch interval) | 2.230 | 2.619 | 0.302 |
| Snapshot, merge and stored-candidate validation | 2.187 | 2.385 | 0.184 |
| Declaration reads after rows (spans, vertices, read IDs) | 1.795 | 2.249 | 0.436 |
| Prepare base/main tree scenes | 1.594 | 1.752 | 0.151 |
| Pre-WAL tree and repair guards | 1.450 | 1.759 | 0.304 |
| Candidate conflict/staleness report | 1.429 | 1.627 | 0.163 |
| Validate that a retry recognizes the candidate | 1.191 | 1.648 | 0.395 |
| Reply thin-store conversion | 0.800 | 1.062 | 0.236 |
| Reply tree-conflict checks | 0.750 | 0.882 | 0.131 |
| Changed/conflicting hunks | 0.625 | 0.701 | 0.067 |
| Landing events | 0.414 | 0.443 | 0.026 |
| Report JSON fields | 0.403 | 0.467 | 0.062 |
| Declaration touched-name preparation | 0.403 | 0.443 | 0.039 |
| Shared declaration-span preparation | 0.400 | 0.421 | 0.017 |
| Undecided-conflict checks | 0.392 | 0.431 | 0.038 |
| Reply policy/fields/output/release remainder | 0.272 | 0.389 | 0.108 |
| Encode plan and retained memo packet | 0.084 | 0.088 | 0.003 |
| Replay candidate for reply | 0.080 | 0.088 | 0.004 |
| Package append batch | 0.029 | 0.045 | 0.014 |
| Initial retry lookup | 0.014 | 0.015 | 0.001 |
| Callback orchestration/release outside the probed phases | 0.009 | 0.019 | 0.001 |
| Declaration stale witnesses | 0.006 | 0.007 | 0.000 |
| Reply setup/release remainder | 0.001 | 0.024 | 0.000 |
| Tree-context key selection | 0.001 | 0.001 | 0.000 |
| Build explicit/graph reads | 0.000 | 0.000 | 0.000 |
| **Callback total** | **21.913** | **26.027** | **3.661** |

Full-precision wall, process CPU, task runtime and runnable-wait sums each exactly match their endpoint differences. All37 child scopes close on the same thread; the only unmatched scopes are the two expected detached-parent ones. One shared tail-return stop has0.505ms observer callback skew, coalesced only after checking identical precise native runtime counters. The old1048 trace still regenerates the same total wall/runtime/wait values with the stronger checks.

This ranking was posted to the lead before any runtime cut. Declaration parsing/materialization/marker rows stays with codex-s4p2. P4 and fixed field/setup work stay with P7; itemsC stays with itemsc, replan transport withP5, footprint tables withP6, mapped state withP3, commit/generation and the independent boot question withgates. No ownership lane is rewritten here.

## Outside the callback

The successful trace's non-overlapping envelope is: callback26.027s, other planning1.655s, server outside planning1.713s, HTTP outside server1.325s, complete HTTP30.720s. Its flags extension is1.267s. The untraced controls' flags entries are also low seconds, not the old95s stall. Current head publishes before acknowledging, so that work is now **inside** the response envelope. `queue_ms` includes planning and must not be added to `plan_ms`.

Cold boot is outside every request measurement. Host load was roughly50–63 on32 allowed CPUs; CPU-pressure `some` was high and memory pressure was also present. Every observed CPU cgroup ancestor has unlimited quota and zero throttled-counter delta. These shared pressure readings are context, not a claim to attribute all blocked time to memory or IO. The callback's3.661s scheduler term means the thread was runnable; it excludes time asleep on a pipe, lock or IO.

## Verification, memory and implementation scope

All five included runs land clean795 with flags132→132 and original-object verification `mismatches 0`. The complete19,317-byte reply,126,807,359-byte objects file,43,598-byte log and862-byte flags table are byte identical across all five. The reply also matches the old1026 control byte for byte, and full store hashes equal that old run. Only the deliberately retagged fixture intent is excluded when comparing with the original historical change.

Parent peak is about4.46–4.47GiB, and largest child about4.75–4.76GiB. Fork-shared RSS is not summed. There is no memory-reduction claim. Per-process peaks and faults are recorded in the evidence.

Diagnostic changes add optional `--sched` and `--nice` replay controls (default nice10 retained), read actual selected-thread counters in GDB, check all CPU/wait partition sums and thread identity, and repair the existing wrapper's quoted GDB `source` filename. An actual GDB preflight now verifies probe initialization. The first failed wrapper attempt had no boundary probes and is excluded from phase and priority results; its owned processes were cleaned by the replay launcher.

No new Lean functions/theorems, changed statements/spec definitions, axioms, external implementations or trusted primitives are introduced. Native current-head build passed; helper syntax/help, actual probe preflight, five real original-fixture comparisons, complete byte equality, exact counter partitioning, legacy-total regeneration, no-sorry-text/TCB/board checks and runtime-source inventory are the applicable gates. This is not a claim to have implemented a scheduler change or rerun the eight daemon suites for a documentation-only patch. The1082 runtime gates remain recorded with that change; the boot regression question remains gates's task.

[Structured evidence](C27-R-land-rerank-evidence.json) includes the full ranking, pressure/cgroup snapshots, receipts, counters, memory, input/native hashes and comparisons. Reproduction commands and the counter limitations are in [the diagnostic README](../tools/diag/c27-land-whole-rank/README.md).

After verification, removed only six owned generated replay stores and the unused partial remote-cache download, 827,831,687 logical bytes. Immutable inputs, frozen binary, replies, flags, counters, traces/perf, journals and manifests remain. No own replay/profiling job remains.

Landing integration is from fresh head1095. Only this task's report, board and diagnostic paths change; 1380 runtime source/support files under spec, machine and vendor remain byte identical. The inherited main conflict in `tools/foot_reuse_test.sh` is outside this task and untouched.
