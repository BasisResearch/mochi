# 1748: real multi-head concurrency check

The retry bound works, but this check does **not** establish uninterrupted write progress. An already multi-head view still holds the FIFO queue during its first plan, up to the configured first-plan deadline. The private daemon later committed two fresh writes without a restart.

The exact 1748 source was checked out and built with six Lean threads. Actual mochi/mochid HTTP requests ran against private copies; no synthetic planner or product-code hook was used. A reverse proxy collected unmodified protocol 4 bodies and ordered their forwarding. Initial private children were paused to force a preceding commit; retry children were never paused. Final binaries are retained at /home/kirancodes/Documents/code/mochi-ws/.worker/p5-incident1748/bin1748 with SHA receipts.

Run 1 admitted a single-head view, then made its candidate stale by landing a sibling. The multi-head retry refused in **10.649s**, with no object/log append or view audit event. The later post-write check hit a real tree-conflict refusal because the test independently created the same directory. That test defect is retained; the run is not labelled a passing liveness test.

Run 2 corrects the probes to unique root files and begins with real heads 1421/1422. The leading land changes them to 1421/1423. It uses loaded mode, pool 2, an 8192 MiB private child cap, 600000 ms first plans and 10000 ms retries. Matching saved flags are copied from the previous checked private store; --boot-rows-max0 avoids recertifying those fixture rows. No request-planning policy or implementation is changed.

Times below start when the first probe POST began forwarding, after boot and client body preparation. Commit times are the daemon's completed-publication journal lines; the JSON also retains the observed earlier log appends.

| Seconds | Event |
|---:|---|
| 46.15 | change1423 completed |
| 677.52 | change1424 completed |
| 719.89 | change1425 completed |

The view refused at 609.54 s, with a 600.631 s request and a 600.429 s first attempt. It was already capped, so 1748 correctly skipped a redundant retry. Both refreshes and both tail lands had completed their first plans and could not pass it because they append changes. Their stale retries then refused in 10.256–10.567 s each. The completed-commit gap was **631.37s**. Three queued clients also exceeded the test proxy's 620 s response wait; their server-side refusal records remain in the timeline.

Only changes 1423/1424/1425 appear in the private audit and appended log; every capped view/refresh/land has zero logical store or audit effect. Both source stores are byte-identical before/after. The daemon has one boot and no restart during the requests. The harness expected the first view to finish and become stale; its assertion fails when the first attempt is capped instead. This is a negative result for uninterrupted liveness, with verified cap/refusal and subsequent-commit observations.

Production's loaded path already has the state. Its expensive multi-head fallback is FState.landMap joining head snapshots; literal byte-store reload is a mapped fallback. P7's merged-view reader is the existing algorithm work for that term. Default decision: record the first-plan FIFO gap and continue the lead-assigned P6b validation, rather than silently change production deadlines or write ordering.

There are no Lean/C changes in this follow-up;1748's equality proofs and standard-axiom assumptions remain. Raw logs, scripts, replies, metadata and private stores are under .worker/p5-incident1748. The companion JSON records hashes and the exact journal lines. P5/P6b split is on the board in 1753: P6b owns RefreshFlatPlan and its larger production matrix; P5 owns independent frozen 1421 moved-base validation and table-cost attribution.
