# C27-R-queue: production's apparent queue is now mostly planning

The largest observed queue blocker was the flags-table extension in the serial
commit lane, already fixed by 1082 and deployed after 1087. The new capture
confirms that the production stall is gone. No new scheduling change is justified
by this window: after the restart there are only **5.497 s of aggregate queue time
beyond the requests' initial planning**, across 70 ticketed requests taking
1,826.848 s in total. This is 0.30% of their elapsed time, down from 43.2% before.

This landing contains the attribution report, compact evidence and offline tools.
It changes no daemon/client/Lean source, ordering rule, pool setting, generation,
cap, specification, theorem or axiom. The fix being confirmed is described in
[C27-R-flagged-extend.md](C27-R-flagged-extend.md): the controlled production-copy
replay reduced flags extension from 95.368 s to 1.109 s and post-reply lane waiting
from 95.990 s to 1.816 s. No new production-copy performance result is claimed here.

## Capture and split

I submitted one read-only script for approval. Root SSH from aws-dev returned
255 (public-key rejection). The lead then ran that exact script on the box and
supplied `.worker/c27-queue/box-readonly.log`; I did not retry SSH. Nothing was
changed or replayed on production. The 955,842-byte capture has SHA256
`60b62003413c0d4193693a12638abe63441e4218fc5612ce8e2c52ccca59ed0f`.
It includes 18 hours of whitelisted journal summaries plus current service and
/proc scheduling data. Analysis uses the final 12 hours ending at the final
journal event, **2026-12-14 12:34:39.405366 UTC** (box 13:34:39 CET).
Different acquisition times explain the small count differences from the lead's
original 12-hour summary. Only completed requests with ticket timings enter the
tables; interrupted requests and requests without those timings are excluded.

The deployment split is **10:18:56.641952 UTC**, PID 1377119's ready line, the
first restart after change 1087 landed. Its boot loaded 1,088 landings. PID 1112609
is the preceding session; PID 1432809 is the following restart at 10:45:44 UTC,
booting 1,099 landings. The journal's ready line does not identify the build
number: I use the first post-1087 restart, rather than pretending the landing of
1087 itself changed the running executable. Splitting on the flags-table count
reaching 1087 at 10:10:32 UTC would classify old executable time as deployed time.

## What the existing timing fields mean

In `spec/Mochid.lean`, `Job.adm` is recorded before the speculative task and its
FIFO ticket are sent. `nextJob` polls until the head candidate is ready (or brings
forward a ready batchless candidate). `worker` records `turn` after that polling:

* `queue_ms = turn - adm` includes the initial planning, pool admission, and any
  finished-candidate wait for its turn. It is **not idle queue time**.
* Request `plan_ms` is the complete initial `attemptIn` duration, starting **after**
  `poolTake`. It includes gate/rows/preparation, child execution, transport and
  memo restoration. The attempt-line `plan_ms` is a narrower child/planner span.
* `wait_ms` is the additional wait on the candidate after `turn`. It is normally
  zero because `nextJob` has already polled for readiness. Zero does not establish
  that a request never waited.
* `replan_ms` is the lane's attempt on the current bundle after freshness failed.
  It follows `queue_ms`; it does not overlap that same request's initial plan.

For this capture, `max(0, queue_ms - plan_ms)` is a useful conservative residual:
combined pool wait, finished-plan waiting, polling and admission/measurement
bookkeeping. It is not a separately measured pool wait. The one post-restart
1 ms `wait_ms` and wall/monotonic timestamp differences limit sub-millisecond
interpretation. Adding `queue_ms` and `plan_ms` would double-count work.

## Twelve-hour ranking

Seconds are sums over completed requests. Before covers 00:34:39–10:18:56 UTC;
after covers 10:18:56–12:34:39 UTC. The windows and traffic differ; per-request
residuals and shares below avoid presenting their raw totals as a controlled A/B.

| Before restart | Requests | Total s | queue_ms s | Initial plan s | Residual s | Replan s / count |
|---|---:|---:|---:|---:|---:|---:|
| refresh | 90 | 4,117.191 | 3,828.728 | 1,343.436 | 2,485.292 | 267.398 / 17 |
| land | 74 | 3,363.245 | 2,892.641 | 1,529.414 | 1,363.227 | 457.313 / 11 |
| workspace-new | 66 | 2,232.944 | 1,688.053 | 1,031.162 | 656.891 | 202.689 / 6 |
| resolve | 30 | 814.265 | 725.024 | 681.665 | 43.359 | 84.610 / 3 |

Five workspace-rm requests add 1.990 s total, 1.908 s initial planning and 0.043 s
residual. Including them: **265 requests, 10,529.635 s total, 4,548.812 s residual**,
17.165 s residual per request.

| After restart | Requests | Total s | queue_ms s | Initial plan s | Residual s | Replan s / count |
|---|---:|---:|---:|---:|---:|---:|
| refresh | 17 | 488.560 | 403.758 | 403.350 | 0.408 | 67.372 / 4 |
| land | 24 | 507.276 | 429.939 | 429.332 | 0.607 | 20.734 / 1 |
| workspace-new | 22 | 608.169 | 477.724 | 476.380 | 1.344 | 34.053 / 1 |
| resolve | 7 | 222.843 | 157.870 | 154.732 | 3.138 | 53.938 / 3 |

Including all four: **70 requests, 1,826.848 s total, 5.497 s residual**, 78.5 ms
residual per request. Mean residual is 99.54% lower than before, observationally.
Despite that, the overlapping `queue_ms` total still says 80.4% of elapsed time.
The additive post-restart ranking is:

| Component | Total s | Share |
|---|---:|---:|
| Initial planning | 1,463.794 | 80.13% |
| Post-turn tail, including commit/publication/render/send | 181.459 | 9.93% |
| Current-generation replanning | 176.097 | 9.64% |
| Combined residual before turn | 5.497 | 0.30% |
| Candidate wait after turn | 0.001 | <0.001% |

The tail is computed as the remaining elapsed time; the existing journal does
not split its WAL, table/publication, render and socket costs. The old daemon
acknowledged before flags publication, so some old lane work appears in the
following requests' timings rather than its triggering request's elapsed time.

## What the requests actually waited behind

The offline analyzer matches initial attempt records by daemon PID, request kind,
workspace, duration and containing time window. Attempts lack request IDs, so
matching is deliberately conservative: 229/265 before and 61/70 after match.
Unmatched records stay unclassified. It reconstructs approximate ready-to-turn
intervals using wall timestamps and the monotonic duration fields. These are
correlations with measured lane spans, not exact kernel tracing. Overlapping
blocker intervals are merged before summing, so they are not double-counted.

Before the restart, the matched requests have **4,206.262 s** ready-to-turn waiting:

| Measured blocker overlapping the wait | Request-wait s | Share of matched wait |
|---|---:|---:|
| Flags extension on the serial lane | 2,571.538 | 61.1% |
| Another request's serial replan | 1,441.428 | 34.3% |
| Union of those two | 4,012.966 | 95.4% |
| Remaining unclassified overlap | 193.295 | 4.6% |

There were nine flags extensions above 10 s, including 172.171 s for 1028,
167.067 s for 1043, **201.554 s for 1054**, **191.515 s for 1055**, and
**222.106 s for 1076**. These ran on the only commit/publication lane. A concrete
chain (all UTC):

* 08:36:19: request 107, land `boot-checked-p5-close`, answered; its ensuing
  extension to 1054 did not finish until 08:39:42 (201.554 s).
* The next land, request 117 `textnote`, replanned for 175.199 s and answered at
  08:42:37. Its extension to 1055 then occupied 191.515 s, through 08:45:49.
* Request 121, refresh `boot-checked-p5-close`, had planned in only 902 ms but
  reached its turn after 493.781 s, then replanned for 15.198 s. It answered at
  08:46:05. Other ready refreshes and lands drained behind it.
* At 09:49:36 a resolve answered, then 1076's flags extension held the lane for
  222.106 s through 09:53:19. The following lands 397/398/399 had residual queue
  delays 241.694 / 248.721 / 156.487 s, followed by their legitimate replans.

After the restart, **4.843 s** of matched ready-to-turn waiting remains. Only
0.132 s overlaps flags extension and **none overlaps a serial replan**. The
largest residual is 2.804 s for resolve request 48 (`boot-cache-fast-restore-p5`)
at 11:08:18 UTC. This is not a minutes-long head-of-line incident.

After-restart flags extension tops out at **3.447 s**, including new flagged
landings 1090, 1093, 1103, 1106, 1121 and 1132. The captured ready lines give
**11 planning slots**; the maximum concurrent count of post-restart ticketed
requests is **4**. There is no evidence here of pool exhaustion. The current
service has Nice=0, CPUWeight=1000, all 32 CPUs and no CPU quota. Its 10.004 s
capture-time sample has no throttling, no thread runqueue delay, 0.00375 s CPU
usage, and no active child. Those idle-time counters do not establish historical
CPU conditions; they rule out a current quota or scheduling-policy mistake.

## Why not remove the generation recheck

The nine post-restart retries cost 176.097 s, 7.387–34.053 s each. Every one
crossed a **real `batch=some` append and publication** between initial capture and
acceptance; no batchless commit spuriously bumped the generation. The compact
JSON lists all nine identities and timings. Examples: resolve `textnote` crossed
1089, refresh `bootrows` crossed 1106, and workspace-new `small-fixed-base` crossed
1126. Existing P5 memo reuse is active: the resolve retry retains both tree and
view keys, but its final plan/reply is still recomputed on current main.

These retries are work done by those requests themselves; they do not currently
produce a ready-request queue in the matched post-restart sample. Suppressing a
real generation change or accepting the old candidate would discard the premise
of `ParallelPlan.recheck_eq` / `validatedWait_eq` and can return an old main or
write an obsolete batch. Likewise, speculative restarting or preempting children
would need a cancellation/resource/cap policy and evidence; it is not a justified
response to a 78.5 ms mean residual. P5's completed `C27-R-replanlane`, gates's
completed write/refresh lanes and active mapped/items work retain their scopes.

**Decision:** keep the already-deployed incremental flags fix. Do not alter pool
size, FIFO admission, caps or generation validation on these data. The next
performance work should target measured request-planning CPU or exact reusable
analysis, not a queue that the overlapping metric makes appear much larger than
it is. This closes the incident attribution without claiming an unmeasured
scheduler improvement or landing a speculative mechanism.

## Reproduction and validation

From the workspace root, using the local capture:

```sh
python3 tools/diag/c27-queue/check.py
python3 tools/diag/c27-queue/analyze.py \
  ../../.worker/c27-queue/box-readonly.log \
  --split 2026-12-14T10:18:56.641952+00:00 \
  --out /tmp/c27-queue-analysis.json
```

`check.py` controls cover planning/queue overlap, flags/replan overlap, duplicate
blocker intervals, reused request IDs across daemon sessions, and unmatched
attempts. It performs no network or daemon operations. The collector is included
for audit; do not rerun it to reproduce an offline analysis.

Gates: offline controls PASS; repeated capture analysis produces identical JSON;
shell syntax, Python compile, no_sorry_text and TCB/board checks PASS. All 755
Lean sources at base1134 are byte-identical. No native binary changed and no new
function/theorem/axiom was added to the verified implementation, so runtime and
statement gates of the already-landed flags fix remain its relevant gates rather
than being presented as newly rerun here.
