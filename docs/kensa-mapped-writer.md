# Kensa writer incident, 21–22 December 2026

## Scope

Mochi 1997 served Kensa with the mapped, hot daemon. Requests 37 and 49 refreshed workspaces at changes 359 and 435 against 436. The writer held each turn through the entire planning attempt. Reads could run elsewhere. No circular wait is needed to explain the outage. A service time over an hour per turn is sufficient.

| Request | Queue ms | Plan ms | Total ms | Outcome |
| --- | ---: | ---: | ---: | --- |
| 37 | 30,454 | 3,600,041 | 3,630,501 | Time cap |
| 49 | 3,524,427 | 3,600,045 | 7,124,476 | Time cap |
| 51 | 7,114,527 | | | Queued behind both |
| 78 | 3,822,197 | 100,325 | | Three heads, manually stopped |

Queue and planning are distinct. For example, request 53 took 7,221,461 ms overall, including 5,916,747 ms in queue, 75,813 ms planning and 27,691 ms publishing. A base-429 board attempt exceeded the 16 GiB child limit. The old mapped completion branch labeled a rendered refusal `answered`. The cap line and the terminal request line have to be read together.

Kensa's temporary loaded configuration used two planning slots and a 180-second cap. The operator merged 439 and resolved the board in 440. No incident write was reissued against production. The private store for replay contains only the first 438 changes.

## Replay controls

Use a new private directory, a read-only copy of the 438 store and the base-429 board overlay. Verify the object and log digests after transfer. Decode complete framed prefixes and require 438 object frames and 876 log frames before taking any prefix. Checkout 435, 359 and 429 against 436. Strip remote and project metadata. Overlay the four changed files and their workspace metadata only on 429. The two refresh workspaces are clean numbered checkouts. Their original unlanded bytes were unavailable.

Each case uses a fresh store and client directory and a loopback daemon. Record boot separately. Command latency includes client preflight, daemon work, transport, and workspace application. Queue comes from the server journal. Sample daemon and all direct child resident sizes together every 100 ms. Their sum includes shared pages more than once and excludes clients. A process-group guard supplements the per-child cap. Keep unredacted logs and samples private.

Wait for the planner entry line before launching the concurrent head checkout. A fixed delay from CLI start is insufficient. On 438 a checkout that wins the race itself merges the three heads to 439. That is a different input.

## Why the existing theorems allowed the incident

1. `handleFoot` took an HTTP admission slot. The 1997 mapped path queued refresh immediately. `workerFoot` selected a job in the wait branch and called `planFoot` synchronously. The loaded scheduler's ready-candidate policy never executed here. `limitsForPool_admit` limits admitted requests. It says nothing about the time to the next completed turn.
2. `planFoot` chose `MappedRefreshQueries.plan`. Its `plan_eq` concludes equality with the reference plan under `RdMachine.RelF2`, `InvSnap`, key-cache validity on successful mapped reads, and `TabIFor` on successful loaded states. This includes the guards and the batch. It has no cost metric. `run_loaded` obtains reader agreement and the tree index safety and key bounds from load and state invariants. The shortened reader needs observational equivalence on relevant queries.
3. On a single head, `LocalRefreshPair.refreshWith` calls the table producer. `retreat_sound` requires a successful dependency chain. The merge prevented that optimization. Taking the fallback is legal. `RefreshRetreat.baseTabOf` can build a complete table by calling `flatFileRd` for every inode. A successful cache lookup must be right. Neither `KeyCache.Valid`, `TabI.OK`, nor `LocalFlatRead.Exact` requires a hit. `SnapshotJoinMemo.tableAt_get`, `table_get`, and `reader_eq` preserve answers with no global bound on repeated reconstruction. The 435 replay spent 270 of 270 sampled stacks below `MappedRefreshQueries.tables` and `buildFlatTab`. The 359 sample also hit the separate conflict route.
4. `TreeQueryRefresh.tryPlan_single` requires a numbered base, one head and empty undecided sets. A three-head frontier takes a different branch. All 317 three-head samples traversed `LocalRefreshResolveStream.inner`, `RefreshByteViews.routeAll` and `LandState.afterLandShared`. Samples inside `LandState.merge` show raw snapshot reads, indexed replay and repeated object decoding. The theorem for the single-head fast path does not apply here.
5. The bounded-child transport caps one attempt. The deadline arithmetic in `ReplanDeadline` constrains the remaining budget passed to a child. It cannot make a queued request run. The daemon machine validates how an available plan enters the WAL. Termination of the abstract pure computation alone provides no physical deadline for the fork, decoding, publication or delivery.

No evidence here contradicts an equivalence theorem. The uncovered properties were work across repeated calls and progress of the mapped writer under concurrent planning.

## Writer contract

`MappedWriter.reserve` is an atomic, single pool attempt. An HTTP admission refusal or a full pool is terminal for this request. The handler plans a refresh once on a pinned publication and retires the watchdog attempt before submission. It drops the planning slot before waiting for the writer. No promise for unfinished refresh work enters the queue.

`join` runs under the same mutex as `take` and `finish`. Each accepted insertion appends one job and sends one wake. The wake contains no identity. The sole consumer selects the actual head using `take`. `pending` includes the active job until the worker returns to wait. A ticket arriving during a turn cannot move ahead of an existing queued ticket. A new plan overtaken by a full round of insertions receives a retryable refusal at submission. This bounds overtaking for admitted candidates. Slow off-lane work can coexist with arbitrarily many *successful* turns before its own refusal.

`joined` bounds the number of predecessors strictly below the configured landing capacity. `bounded` proves selection within that many predecessors plus one turn for arbitrary later arrival lists. `take_pending`, `finish_pending` and `join_pending` describe the outstanding list. At dispatch, `refresh_never_plans` excludes an on-lane planning call even for a missing candidate. `commit_pinned` requires both a prepared plan and equality of the current generation. `stale_terminal` means zero internal retries. A retry by the client is a new request. Failure to acquire capacity, expiry and staleness all count as terminal outcomes. They do not guarantee a successful refresh under continuous conflicting writes.

Runtime assumptions include reliable mutual exclusion and wake delivery, one live consumer, invariant publication generations, correct native transport, fair scheduling, memory availability and finite service of every predecessor. A real-time bound additionally needs a bound on each service interval, including non-refresh planning, filesystem calls, row updates, publication and promise completion. A child planning limit by itself is not that bound. No statement here proves kernel scheduling, disk latency, memory usage or end-to-end availability.

### From a successful join to release

The writer module used for the bridge has SHA-256 `413cf977b91bdbd9034ffedb7055985d7b1e2154b3187c88bb993176b80b5612`. Revision 1998 supplies `QueueProgress.by_rank`. In `MappedWriterProgress`, `Tick.project` converts each executable queue transition into that theorem's outstanding list recurrence. If every nonempty window of B ticks has some release, `join_to_release` places the joined job's release in the half-open interval from n+1 to n+1+cap×B. The service premise is independent of the identity of the job. This is a bound in ticks after insertion. It excludes the cost before joining and requires a bound on service that the OS and the WAL do not prove.

### What makes a release inevitable

`WriterLiveness.lean` derives the release premise from phase completions in a fault-free execution. A pulse records completion of one phase. Idle ticks and arrivals count as zero pulses. An unselected head has rank five. Once selected, its route, plan, apply and reply phases have ranks four through one. The apply phase includes WAL calls, server actions and publication. `Writer.refresh_skips_plan` excludes the planning phase for a queued refresh by using the same `dispatch` as the worker.

`Writer.enabled` gives a possible next phase. `Move.decrease` and `Writer.no_release` show that arrivals cannot restore rank and that each completed phase consumes rank until a release. `Writer.five` therefore yields a release within five phase completions starting from a nonempty queue. The FIFO proof from revision 1998 then gives two results.

* `Writer.live` derives eventual release of each pending job if phases keep completing. It assumes no fixed duration.
* `Writer.bounded_release` takes a successful join at tick n and at least one phase completion in every B ticks. It places the job's release at a tick m with n+1 ≤ m < n+1+cap×(5×B). Here cap is the queue capacity. The bound excludes pre-queue planning and counts ticks, not milliseconds.

Both statements apply to executions following the modeled transitions. They do not prove that the native worker always produces such a trace, that a phase blocked in I/O returns, or that a release delivers a successful client response. The MBP build includes all four modules, with the supplied bridge and liveness proofs unchanged. The scheduler, bridge and liveness files start with SHA-256 values `413cf977b91b`, `2b02e4efd23a` and `484f487710dd`.

### Work accounting

`build_misses` counts the file labels missing under membership of both changes on main. `measured_eq` counts one history row per distinct inode per main entry and the sum of excess parent counts per inode. `three_heads` counts two additional joins per inode for a fresh preview with three parents. The implementation also scans history for labels. `meteredHit_eq`, `labelCandidates_bound` and `labelBuild_eq` count these visits. Each candidate inode with an entry in the published table causes one scan of main, whether the labels match or differ. `labelBuild_zero_misses` covers the case where every candidate hits. When strict flattening fails the candidate list is empty. The bound for that list then says nothing about the cost of fallback reads. The separate strict failure and fallback lemmas expose this distinction.

These units exclude individual join internals, flattening, fallback paths, allocation and wall time. On conflict paths `RefreshRd.readConflicted` still compares workspace bytes and may materialize both views. Successful conflict synchronization may also read undecided paths again to construct the conflict side files. Replays must independently establish whether the path applies and whether end-to-end performance is sufficient.

### Additional cleanup incident

An AWS workspace GC stopped at its caller's 280-second limit. The source ran remote status before ruling out a workspace by age. Three recent synthetic workspaces caused nine requests before the change and zero afterwards. With zero grace, all three still required served status and survived failed requests. This can explain long stalls while a server is slow. The AWS invocation had no request-level trace establishing a causal link to the Kensa queue. The timeout bounds remote status transfers. Filesystem scans, process startup and mutation are outside this bound. It does not bound the whole sweep or interrupt a mutation. No production GC was run for this investigation.

## Bounded baseline observations

The following standalone test daemon and CLI pairs were built from 1997 on the MBP. They used a 14,000 ms child time budget for synchronized peer runs and a tighter memory guard than production. These times are capped observations. They are not estimates of uncapped completion. Each peer started after planner entry. RSS is the highest simultaneous parent plus direct child sample.

| Replay | Refresh CLI ms | Refresh plan ms | Peer CLI ms | Peer queue ms | Peak MiB | Outcome |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| 435 to 436 | 18,437 | 14,018 | 28,189 | 12,939 | 3,567 | Refresh refused, peer checked out 436 |
| 359 to 436 | 17,149 | 14,015 | 25,702 | 13,072 | 3,589 | Refresh refused, peer succeeded |
| 359 to 438, three heads | 17,957 | 14,015 | 35,463 | 13,052 | 7,950 | Refresh refused, peer merged to 439 |

The unsynchronized board run against 436 reached the 18,017 ms planning cutoff, stayed at 429 and returned in 38,918 ms. Its peak was 3,194 MiB. The early check consumed a separate budget. The profile captured repeated calls through `LandAdmission.paths`, `snapRd`, `snapMapIndexed` and `changeAtMS`. The first 438 board run saw the peer publish 439 before planning and cannot stand in for the original three-head case.

The production version and client feed stayed at 1997 during these trials. The checked rollback copy includes the previous daemon, CLI, sources, client feed, Kensa override, health tools and units. The most recent production observation at this checkpoint was a successful 4,069 ms land in recovery mode. These observations do not establish safety of the new planner.


## Loaded hot retry incident

At 03:41:20 UTC request 368 finished with `refused:time`. The initial status read took 1,791 ms. Two refreshes pinned generation 10. The 43,552 ms attempt chose the moved branch. By the time it reached the writer, generation 11 had been installed. The writer called `attemptIn` with `usePool=false`. `retryBounded` received the proven `ReplanDeadline.retryBudget` of min(180,000, 10,000) ms. The attempt used 10,097 ms and the command took 53,674 ms at the server. The 43,561 ms queue interval includes concurrent planning. It must not be added to 43,552 ms a second time.

The old `retryBudget_bounded` is an upper bound on a supplied budget. Neither it nor the validation theorem says a stale request can complete within ten seconds. The generation guard was correct. The request stopped before the WAL. A client with that explicit refusal can keep its workspace, recheck status and send a fresh request. Repeated timeouts still need diagnosis. A dropped connection without a refusal has an unknown outcome. Check the workspace base and server history before deciding what to repeat.

In loaded hot mode with child planning and the write lane enabled, a refresh acquires a free pool slot or receives a busy refusal. It joins the writer only with a finished result. If the bundle moved, the worker discards that result before any actions, schedules at most one replacement outside the writer, and returns to the queue. Both attempts share the original admission deadline. An expired plan or second generation change is terminal. The strict FIFO option and in-process mode retain their original policy. The 10 s limit for serialized retries is unchanged.

`HotRefresh.route` is the production decision. `accept_pinned` requires freshness and time left, `retry_once` allows only the initial stale result to request a replacement, and `retry_budget` accounts for elapsed time including handoff under a monotone clock and a child respecting the remaining allowance. `moved_again` rules out a second retry. The deadline is sampled again at attempt registration, before the child launch and at writer dispatch. Scheduling pauses and native teardown can delay a refusal. There is no claim of a real-time bound on the socket response.

The hot regression uses a real publishing land to move generation 0 to 1 while a dirty refresh is stopped. The replacement is then stopped for 10.5 seconds. A third client reads the new head during that pause. On resumption the refresh must advance its base, include the published file and retain its own edit. The test compares both log and object bytes through restart. This reproduces the scheduling condition of request 368 with a small fixture. It does not claim to reconstruct that agent's private unlanded files.

## Client preflight and cleanup

On 1997 a conflicted numbered base could lose the single-sided status dictionary. Full status then returned HTTP 409. This blocked refresh before the server saw a refresh operation. The compact status path and the full path must agree. The bounded alternate status computation now uses `ConflictStatus.plan_eq` and `RdMachine.planKey_sound` with the same reader and cache hypotheses. The second child shares the original read deadline. A failed child, oversized cache entry or elapsed budget is terminal. Optional basis priming after checkout may decline immediately when the pool is occupied by a refresh. A cache miss does not invalidate an otherwise successful checkout.

GC skips a remote status request only when both age rules prohibit any deletion. The status deadline does not apply to mutations. Candidate selection fails closed on uncertain tree identity or activity. After the removal round trip, GC rechecks the workspace identity immediately before a same-filesystem rename into a private sibling. A build directory gets the same check even if several other outputs were removed first. It checks the moved tree and verifies the original name is unused. A mismatch leaves a reported recovery copy. The marker lock coordinates cooperating GC runs. An unrelated process with a pre-existing open descriptor can still write after the final check. A late refusal can also follow a server-side workspace removal record. Ordinary explicit removal uses the previous path.

## Private refresh release checks

The table separates command completion from concurrent writer availability. All runs use a 14,000 ms planner limit and 7,500 MiB child setting. The three numbered pairs used the same 1997 CLI. In every standalone mapped baseline the CLI exited 1 on time. The new replies exited 4 with four explicit open conflicts. Their JSON bytes, workspace contents, mode metadata and bases matched loaded mode. The conflict paths also matched the private checkout. These are completed conflict diagnoses with no base advancement. None is counted as a successful move.

| Base → frontier | 1997 CLI ms | Candidate CLI ms | Candidate plan ms | 1997 / candidate peak MiB |
| --- | ---: | ---: | ---: | ---: |
| 435 → 436 | 17,016 | 7,916 | 2,886 | 3,563 / 2,735 |
| 359 → 436 | 16,970 | 6,794 | 2,503 | 3,590 / 2,643 |
| 359 → 438 | 17,113 | 10,076 | 7,082 | 3,319 / 2,858 |

| Concurrent refresh | Peer queue ms before / after | Peer CLI ms before / after | Refresh after | Peer base |
| --- | ---: | ---: | --- | ---: |
| 435 → 436 | 12,939 / 0 | 28,189 / 15,362 | Open conflicts | 436 |
| 359 → 436 | 13,072 / 0 | 25,702 / 18,509 | Open conflicts | 436 |
| 359 → 438 | 13,052 / 0 | 35,463 / 34,017 | Stale refusal | 439 |

The three-head peer merged once. The stale refusal is a writer progress result only. It left the original workspace unchanged. CLI time includes materializing files and optional status caching. A zero-millisecond queue measurement means below the journal's timer resolution. Trials are bounded observations, not population estimates. Other MBP jobs overlapped parts of these runs.


### Loaded control, board and checkout

The same 14 s limit produced the following completed conflict diagnoses on the 1997 loaded control and a second candidate run. Each result had the same JSON digest, workspace and metadata digests, base and append counts. All CLI times in the table include preflight. Loaded queue time includes its own overlapping planning. The new mapped queue starts after preparation.

| Replay | Loaded / mapped CLI ms | Loaded / mapped plan ms | Loaded / mapped peak MiB |
| --- | ---: | ---: | ---: |
| 435 → 436 | 12,529 / 5,217 | 10,415 / 2,217 | 7,877 / 3,097 |
| 359 → 436 | 13,303 / 5,328 | 11,191 / 2,417 | 9,570 / 2,737 |
| 359 → 438 | 14,474 / 9,931 | 12,422 / 6,950 | 8,510 / 2,946 |

The separate 50 s series matched all six loaded results. Peak MiB is sampled RSS. The 7,500 MiB per-child setting does not bound a sum of RSS readings. The MBP also used an 11,000 MiB sampled aggregate guard. Darwin and the Linux production host differ in memory accounting and process supervision. The deadline harness substitutes live Darwin RSS for Linux procfs in its memory test only.

| Replay | Loaded / mapped CLI ms | Mapped queue / plan ms | Loaded / mapped peak MiB |
| --- | ---: | ---: | ---: |
| 435 → 436 | 12,708 / 6,804 | 0 / 2,312 | 8,147 / 3,050 |
| 359 → 436 | 11,035 / 5,609 | 0 / 2,499 | 9,893 / 3,133 |
| 359 → 438 | 13,501 / 11,950 | 0 / 8,172 | 8,687 / 3,010 |
| Board 429 on 436 | 10,165 / 17,790 | 1 / 11,292 | 4,628 / 3,293 |
| Board 429 on 438 | 7,927 / 22,123 | 1 / 14,437 | 4,830 / 3,325 |
| Head checkout on 436 | 19,212 / 12,915 | 0 / 1,524 | 4,573 / 3,275 |

Before the fix, the two mapped board commands under the same cap took 76,992 and 32,713 ms. Peaks were 3,604 and 2,396 MiB. The early guard and the principal planning attempt have separate budgets. Loaded mode remains faster for these two standalone board commands. Both implementations returned a committed change with four conflict obligations, CLI exit 3. The private stores have their own change numbering.

### Duplicate validation

For a stale land, rebuilding the base for each query was costly. `MappedLand.run_eq` justifies a historical table with the same cache validity, loaded-state invariant, reader agreement and publication hypotheses as the refresh route. An eligible header match only selects an evaluator. `priorLandingWB` still validates the actual original submission. The optimized evaluator retains packed bytes across prefix recovery, and avoids evaluating unused reply inputs. `beforeChange_eq`, `retryReply_eq`, `packedPlan_eq` and `retryPlan_eq` establish the equalities used by `MappedLand.plan_eq`, including the repair guard. A full loaded replay inside the bounded child can still be expensive on a potential duplicate. There is no change to the daemon's store or mode.

A private reissue used the complete original 429 workspace after the first reply. The two first attempts took 18,003 and 20,452 ms. The repeats took 31,890 and 30,697 ms. The repeat plan times were 28,486 and 27,268 ms. Both receipts matched their originals byte for byte and both repeated journal entries reported zero durable writes. The two stores stayed at 437 and 439 with 874 and 878 log frames. All four overlay files were identical to the originals in both the first and repeated workspaces. Loaded repeats took 28,456 and 34,682 ms. Loaded / mapped peak RSS over both commands was 8,434 / 7,491 and 6,897 / 8,127 MiB.

Concurrent head checkout after the board requires another real change. Log inspection showed one board land based on 429 followed by one zero-write merge with parents [436, 437] or [436, 437, 438, 439]. The peer got 438 or 440 respectively. A second board land would violate this shape. This test is different from replaying exactly the same land.

### Request 368 paired test

Run `python3 tools/remote/hot_refresh_test.py --mochi "$CLIENT" --mochid "$AFTER" --compare-1997 "$BEFORE"`. Use a private store on the MBP. The test holds the publishing land first so that both daemons observe the same generation change, even if the earlier daemon keeps unready tickets in order. Both daemons use the same 30 s cap. The test deliberately delays the replacement attempt. The timings measure availability and budget handling under that delay.

| Daemon | Stale replan ms | Peer queue ms | Peer CLI ms | Refresh |
| --- | ---: | ---: | ---: | --- |
| 1997 | 10,002 | 9,967 | 10,022 | Refused on time, base 1 |
| Candidate | 10,590 | 88 | 148 | Answered, base 2 |

A second pair reproduced the refusal at 10,005 ms and the completion at 10,714 ms. The peer queued 9,967 and 17 ms respectively. Separate cases force another generation change and expiration of the residual budget. Both return an explicit non-writing refusal, leave the original edit intact and permit a fresh request in that same workspace. The test checks elapsed time, the child being reaped, request-specific attempt counts, unchanged objects and log, restart and the actual new base.

The slower private cases use numbered checkouts with the captured frontier and reconstructed local inputs. They do not establish how long a different workspace with different unlanded edits would take. A terminal refusal, a syntactically valid HTTP reply and a successful base advancement are three distinct observations.

## Board concurrency and final release checks

| Board and checkout | Board CLI ms before / after | Peer queue ms before / after | Peer CLI ms before / after | Peak MiB before / after |
| --- | ---: | ---: | ---: | ---: |
| 429 on 436 | 76,366 / 19,933 | 22,128 / 15,368 | 66,049 / 61,058 | 7,628 / 7,629 |
| 429 on 438 | 41,505 / 20,550 | 35,026 / 16,600 | 84,641 / 55,266 | 7,610 / 7,674 |

Both clients overlapped at the server. Their receipts, change counts, working files, modes and bases matched 1997. Board planning still uses the writer. The refresh exclusion theorem does not cover that interval.

The MBP check against 2001 counted 11,617 existing theorems, 173 specification definitions and 70 new theorems. The two changed paths in 2002 were Mosshi tools outside the specification. No statement, specification definition or pin exception changed. Four dependency hashes changed. `MappedRefreshQueries.run_loaded` mentions the new implementation. `MappedRefreshQueries.plan_eq`, `MappedRefreshTree.plan_eq` and `FullStatusBasis.attempt_eq` transitively reference it. All four still check against the existing reference semantics.

Independent review identified races in worker retirement, deadline accounting and GC. The revisions included retaining the admission deadline across registration, checking identity immediately before rename, and revalidating the moved tree. GC now has a deterministic replacement-during-RPC test. The post-rename tests also exercise recreation, with timing dependent on local scheduling. The reviewer approved the final source changes.

Checks covered mapped and loaded remote commands, the agent workflow and coordination, resolution races, stale land and mode continuation, status and refresh rows, full capacity, stopped children, read deadlines, journal health, telemetry, upgrades, merge notices, trusted files and proof placeholders. Seven actual-worker deadline cases checked unchanged object and log contents and absence of server effects on refusal.

### Standard landing benchmark

Run `tools/remote/perf/land-bench.py` with `--combined --mixed`, the 1997 CLI, and 1997 and candidate daemons. The initial historical table optimization raised median latency on stale mode edits from 202 to 251 ms in three rounds. A successful linear retreat over at most two changes with no retry header now keeps the existing short path. This covers both a mode companion and two ordinary changes. Merges and possible duplicates keep their separate checks.

Final three-round medians follow. Serial groups contain nine observations and pairs contain six individual calls. Serial receipts, store growth, restart hashes and executable bits matched in every round. Other MBP jobs ran concurrently.

| Operation | 1997 / candidate CLI ms | 1997 / candidate plan ms | 1997 / candidate max MiB |
| --- | ---: | ---: | ---: |
| Fresh content | 126 / 130 | 43 / 45 | 83 / 84 |
| Stale content | 198 / 175 | 89 / 67 | 87 / 83 |
| Paired content | 202 / 209 | 60 / 73 | 90 / 94 |
| Fresh mode | 144 / 155 | 54 / 55 | 94 / 92 |
| Stale mode | 228 / 246 | 113 / 124 | 102 / 101 |
| Paired mode | 399 / 366 | 155 / 139 | 106 / 104 |

The final stale mode median was still higher in these samples. Its first round took 108 / 107 ms of planning. The final MBP daemon, SHA-256 prefix `28ac0daa03e5`, also repeated the 14 s standalone refresh set in 6,473, 5,878 and 10,982 ms respectively. All three again returned four open conflicts, with exact loaded reply, metadata and file parity. Sampled peaks were 2,884, 2,909 and 2,893 MiB.
