# Bounded commit retries and real planning deadlines

A stale plan could re-enter the serial parent path or do flags/reload preparation before its child timer started. It could occupy the commit lane while the cap was checked only after completion. Commit retries now get min(landHardMs, 10000) ms, use ready flags only, and execute their pure preparation and fallback in the existing bounded child. A missing child, missing ready flags or invalid candidate refuses before entering the WAL.

One absolute deadline covers checkout, subsequent planning, parent preparation and packet decoding. Every child receives the remaining budget. Only the native child is exempt from the parent watchdog. A parent computation that cannot be interrupted retains the existing refusal and exit75 policy, checked every100ms. Native setup is included in its timer. A watchdog refusal is claimed against a live attempt and carried through retirement, preventing a late result from entering the machine. Native MT IO.Ref.modifyGet uses the existing take/xchg lock; no new primitive is added.

The retry preserves the existing packed encoder and its sound input memo. Its output memo is unused, so an empty parent graph context avoids rebuilding that context on the lane. retryEncoded_eq and retryEncoded_roundtrip preserve the complete old Plan; retryValue_step_eq and ReplanDeadline.accepted_eq preserve the prepared-request machine step under the existing waiting-snapshot condition. expired_no_step and unavailable_no_step give no machine step on refusal. The other transport equality proofs preserve the old functions with a no-op callback. All15 new proofs use standard axioms only. The existing faithful fork/pipe, publication and reader/cache contracts remain; clocks, scheduling and termination stay in the existing shell boundary.

P3 retains the flags producer and cache shape. Itemsc retains view planning; its1742 diagnosis identifies FState.landMap's joins over every head key as the expensive term, rather than only a store reload. The bound covers that work too. Incoming Reads/WsNewB groundwork and P6's ten profiling lines are retained.

The native harness compiles the actual daemon source with only its entry point renamed, then runs the actual worker. It forces a stale generation and a following ready request. The production view takes the real single-frontier checkout shortcut; synthetic planners are used for the isolated slow/following jobs. Setup starts the long-lived worker and shares its loaded state before timed admission, as the server does. Test cleanup closes the worker before intentional negative assertions.

On the frozen1421-landing production fixture, with the production3222MiB private child cap:

| Shell | Case | Request ms | Harness exit | Server effects |
|---|---|---:|---:|---|
| baseline | normal | 6423 | 0 | one matching audit event |
| baseline | cap | 6326 | 1 | one matching audit event |
| candidate | normal | 9595 | 0 | one matching audit event |
| candidate | cap | 365 | 0 | none |

The baseline150ms-cap failure is intentional: it returned the full checkout and appended an audit event. The new path refuses with no audit event and lets the following ready request finish. The uncapped32MB reply and audit bytes match exactly; all four object/log pairs and the original seed are unchanged. Process HWM includes loaded-fixture preparation and is recorded separately in the JSON; these are request measurements, not boot or mapped-memory claims. The exact incident's multi-head workload was not reconstructed.

Native unit tests also verify slow-child refusal, child-start failure without a parent fallback, successful packed retry, and a blocked flags-prefix deadline (safe exit75 expected). All13 real HTTP/runtime suites pass in both modes, together with publication and negative flat-conflict checks. 10957 existing theorem statements and 173 Spec definitions are unchanged with exact meanings; all20 old shell theorem declarations remain unchanged. no_sorry_text reports0; TCB and board checks pass. Pre-land fuzz status: passed.

Reproduce with tools/remote/replan_deadline/build.py and run.py. run.py optionally accepts --fixture COPY and always copies its objects/log into new private test directories. Raw execution receipts are retained in the Framework's .worker/p5-lane-deadline; prior C9/C10 runs that included worker startup or failed test cleanup remain diagnostic and are not this final table.
