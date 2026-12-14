# C27-R-refresh-tail — codex-s4p2

Certified per-inode tree placements remove the largest remaining independent
cold-refresh term. Claim977; source prepared on clean head979, preserving the
concurrent `LandNative` import of P3's `TypedPaths`. Source landing is this change.

The immutable production-copy fixture is head804, full checkout1534 files,
base804, no edits/reads, cold flags cache. One daemon, plan-pool1, six Lean
threads. Boot is outside request timing. No own heavy jobs overlap any replay.
Host fleet load is uncontrolled, so keep both orders and every sample.

| Run | cold flags s | child s | request s | parent peak KiB |
|---|---:|---:|---:|---:|
| Baseline977 |51.932|21.238|73.188|9323224|
| Candidate977 |37.506|20.703|58.228|9329892|
| Candidate977 repeat |39.654|22.274|61.952|9324856|
| Baseline977 repeat |49.086|20.572|69.681|9307420|
| Baseline mean |50.509|20.905|71.4345| |
| Candidate mean |38.580|21.4885|60.090| |

Whole request improves15.881% (11.3445s); cold flags23.618% (11.929s).
Child timing is unchanged within variation. No boot improvement claimed.
Every complete CLI reply (SHA9343ecd91fab323bbb0d35a24000ac3ded1d7eb8fbeecdc1782a777a110394a0),
134 ordered flag rows (SHA241b736777053fa86a35691168dfdba704374109da9fa894d598969ffec59177),
all1534 file bytes, and both store tapes are identical. Every request publishes
no batch, leaves44093 log bytes, and has zero wait/replan. No production replay
or box mutation. All disposable copy daemons stopped by their harness; copies
removed only after saving flags, checkout manifests, replies and store hashes.

The actual971 certified loader is profiled by `RowsSharedProfile`, with erased
`SnapsHave` carried through submits/lands. The older hash/land diagnostics retain
the original merge and must not be used to rank the deployed candidate. Pure
results cross IO refs, affecting sharing, so the split is a rank, not an HTTP
benchmark. Current-reference47.45swall/4508384KiB versus cache34.87s/4540312KiB:

| Cold term | reference ms | cached ms |
|---|---:|---:|
| Strict tree cleanliness,290 checks |13062|742|
| Stale detection |7863|7211|
| Object indexing |6631|6640|
| Submit |6524|7577|
| Land with971 shared histories |5589|5672|
| Line cleanliness,7079 checks |1644|1653|
| Object decode |1070|1123|
| Writer index |474|544|

`TreePlacesCache` rebuilds groups/support in the exact original order, reusing
an inode's placement only when its entire ordered group equals the cached one:
IDs, raw operations and complete past lists. Pointer equality shortcuts exact
equality; pointer inequality does not justify a hit or miss. Each cache entry
carries an erased proof of its result. Retain only the latest groups, replacing
the cache after each tree check. Existing rootedness and distinct-location checks
remain exact. No giant ancestor set, causal-order, unique-ID, clean-tree, prefix
or external cache agreement premise is added.

`flattenCached_eq` proves the exact ordered flatten output, including errors.
`lastRowCached_eq` and `bootTreeStep_eq` preserve rows/state, and
`bootTreeFold_eq` lifts it through arbitrary replay.
**`loadRowsTreeB_eq_loadRows`** proves the entire old result for arbitrary object
and log bytes: all state fields, ordered flags and exact error strings. It has
no caller assumptions. Existing `SnapsHave` is established internally from empty
and preserved by every successful submit/land, including malformed tapes.
`loadRowsSharedB_eq_tree` installs the implementation with `csimp`. No old theorem
statement or Spec definition changed; all old `Mochi` source bytes are unchanged.
The sole old runtime edit is `import Mochi.Hot.BootTreeCache` in Mochid.

Memory is **not reduced**: maximum parent9329892KiB=8.89768GiB; baseline maximum
9323224KiB. The standalone cold loader reaches4.30-4.33GiB, while the daemon
retains its original roughly4.3GiB state. The rise is during cold rebuilding,
before the planner child. Together these account for most of the near-doubling;
this is evidence for the second full replay state as the dominant peak, not a
live-heap allocation census. The cache adds about31MiB in the standalone split.
RSS remains higher after the replay state is discarded, consistent with allocator
retention; no precise retained-heap claim. Do not add parent and child RSS, since
they share inherited pages. P3 owns removal of the loaded parent; this time fix
does not claim the under1GB goal. Avoiding a second cold replay is future work.

Residual independent cold terms are submit/stale/object indexing (about6-8s each).
ItemsC/itemsc, P6 footprint tables, P5 replan/binary and gates lanes are untouched.

Native differential:14000 tree/cache transitions,1266 dirty, plus428 full loader
cases; zero mismatches. Repeated groups, growth, shrinkage, reordering, changed
pasts, duplicate IDs/deps, tombstones, cycles, missing parents and clashes are
covered. An independent original flatten body has an equality proof. Native
callers reach the new cache, exact list equality and original placement fallback;
the negative caller check refuses the frozen old daemon. Certificates disappear
from native helper arguments.

First full977 gates PASS:8229 old theorems/173Spec definitions unchanged,
meaning_exact=true; all11 own lemmas use only propext/Classical.choice/Quot.sound;
no_sorry_text0; default/native,TCB,board,caller checks and all four integration
suites (remote,retry,limits,daemon_crash). Crash:60 acknowledged edits,64attempts,
5kills,6quiet checks, every acknowledgement exactly once. All14428 new native
cases and4744 previous cases pass. Fresh979 source gates also PASS:8235oldtheorems/173Spec unchanged,
meaning_exact=true,11standard-axiom proofs,text0,TCB74entries/92files,all19172native
cases0. An explicit `nice lake build mochi mochid` then rebuilt the final native
daemon; caller checks and all four integration suites rerun PASS. Finalnative
crash:60edits,62attempts,3kills,6quietchecks,acknowledgements exactly once.
Final exact-native979 copy PASS:request63.048s,cold40.026s,child23.001s,boot40.315s(outside request),parent peak9328468KiB. All6copy replies/134flags/1534files/store tapes match exactly. All708Lean sources unchanged through the final copy. Raw logs, manifests, statements, native artifacts and
measurement JSON are under `.worker/c27-refresh-tail/`; public machine-readable
summary is `coord/C27-R-refresh-tail-evidence.json`.

Reproduce in `spec/` with `env LEAN_NUM_THREADS=6 nice lake build mochi mochid`; build
`tree_cache_check refresh_rows_shared_profile refresh_rows_tree_profile` from
`tools/diag/c27-refresh-profile`. Use its drivers on the immutable804 store.
For HTTP, use `tools/diag/c27-conflict-enum/replay.py BINARY SEED FIXTURE CLI NEW_OUT`;
only one own heavy replay at a time, then run the four standard integration suites.


Validation correction retained for provenance: `lake build` defaults to libraries
and does not relink `mochid`. The first fresh-head source gates were valid, but
that integration/replay pass used the earlier977candidate. Its extra copy took
68.121s(cold43.680/child24.428), outputs identical; it stays outside the matched
ABBA mean. The gap was caught before landing, then fixed by the explicit native
build and complete integration rerun above. The deployable artifact is
`.worker/c27-refresh-tail/mochid.native979`,11987592bytes,SHA
7d6cf48adccbee038953af6c7b947da4ce9088ba4ee68838485cefcbec630610.
