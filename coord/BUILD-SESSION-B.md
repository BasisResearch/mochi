# Worker sessions

## Checked before implementation

A's single-process session contract is in [BUILD-PERF.md](BUILD-PERF.md)
at 2252, extending BUILD-INTERFACE.md at 2251. One scheduler invocation owns
one generation per selected worker. All requests to that worker share one
immutable tree. Missing inputs must be complete before dispatch. Only a matching
positive completion may be staged with its trace. Only the coordinator
may publish. Losing the process invalidates outstanding replies and the
worker generation. No call waits for a publication while holding a slot in
the compiler. Draining requests precedes EOF and scratch removal.

On 29 December TLC 52a6ba2 checked A's Session (15821 generated, 6461
distinct, depth 28), B's Handoff (12476 generated, 5009 distinct, depth 33)
and Memo (1193 generated, 442 distinct, depth 9). All passed. Session
checked complete responses, inputs ready, key soundness, no stale replies,
lost updates or starvation and eventual close with a surviving worker.
Handoff requires private return before trace completion. The opposite
ordering deadlocked at depth 2. Rechecked the Veil Handoff.publication
and Memo.exactReads proofs in the isolated Lean 4.35.0 proof package.
These models assume trusted compiler inputs, complete verified artifacts
and atomic publication. The proofs cover the models. See below for
operational checks of the Python implementation.

## Native plugin check

At 2251 plus A's draft, test_worker_inputs.test_precompiled_library
failed on macOS and Linux when loading Plugin. The session log after
EOF gave the exact missing file, $prefix/.lake/build/lib/lean/libLake.so.
Lake.Config.InstallPath.findInstall? treats LAKE_HOME as a source tree
unless the executable is collocated with Lean. A one-line experiment
placing the native session at shim/'bin/session' fixed the test on both.
The worker integration keeps the pinned compiler and session interface
from A. With the path corrected, 40 tests passed on the Mac (72.864 s)
and vibux (28.938 s). The test set covers the
scheduler, generation pipe, worker inputs, dispatch store and session.

## Placement model checked before changing the ranking

The forced AWS slot spent 220.73 s fetching inputs and 20.56 s compiling
Mochi.Shell.LocalLandRead. It had 522 dependencies. A free slot can cost
more than waiting for a busy producer with the inputs already installed.

Locality.tla restricts Handoff's assign step to minimum estimated cost,
keeping completion and loss enabled independently. A diamond with an
import costing twice a slot wait exercises this choice. TLC with one
worker, two with one survivor, and two with no survivor guaranteed
checked 24, 602 and 12929 distinct states (depth 17, 25, 34). No errors
for deadlock, exclusivity, closure, publication after trace, no lost
updates, starvation, termination or survival. The three runs used the
Workers and Reliable constants of single.cfg, survivor.cfg and loss.cfg
with Locality.cfg. The Veil Handoff invariant holds for every allowed
assignment and is inherited by this restriction. No estimate may admit
a worker, make an active attempt wait, or affect the publication check.
The model checks the ordering and progress, not the quality of the
time estimates.


## Operational checks

The two regression runs passed with 93 successes and two expected
failures. On 2252 the statement check took 1027 s. The one-line session
path correction was staged during the second suite. The 40 worker tests
and the compiled CLI check ran with that correction. In a private store
the CLI invoked the packaged worker over its Unix socket. Dango discovery
was a fixture. One cold module took 3.932 s, then a second workspace
restored it in 0.854 s. The endpoint observed one probe, one build, one
close. The test also checked workspace prefetch and release.

The Dango archive reproduced byte for byte on the Mac. The Python loader
read the exact Session.lean from the archive. No live profile, Dango
target, service unit or hook changed. See [measurements](BUILD-PERF-B.md)
for the real two-host results and remaining performance limits.
