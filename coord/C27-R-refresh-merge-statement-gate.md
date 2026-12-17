# Refresh statement-gate incident

Actual restoration: **1786, clean**. 1785 was only a board acknowledgement/claim.
The original RefreshFlat module was restored byte-exact; the optimized algorithm
is retained under RefreshRetreat with plan_eq_original.

I gated producer1783 against1777, then ran raw refresh. Refresh automatically
published1784 before I checked the combined tree. That was my gate-ordering
error: a passing leaf gate did not cover the newly joined tree. The post-merge
audit caught seven changed types and five meaning changes, but publication had
already happened. No statement-change approval was obtained or implied.

The direct **1781 → main1787** tree-check used independently checked-out numbered
snapshots, built every Mochi module and extracted both trees with the same
leanfacts binary. Exit0:11155 old theorems,173Spec definitions, statements_changed=[],
spec_defs_changed=[],approved_changed=[],meaning_changed=[],meaning_exact=true,ok=true.
The full unabridged result is C27-R-refresh-merge-1781-to-1787.json. The fix based
on1788 passes that same11155/173 check; C27-R-refresh-merge-statements.json.

## Preventing the ordering error

Use `python3 tools/checked_refresh.py OLD_SPEC NAME --remote URL --out REPORT.json`
for spec integrations. OLD_SPEC must be an independently checked numbered
baseline, not the candidate. The driver obtains a read-only joined view, builds
and runs the existing statement check **before sending refresh**, and requires
an exact empty statement/Spec/approval/meaning delta. It refuses older clients
or daemons that cannot carry/check the witness. The daemon compares the exact
checked head frontier at its commit boundary; a concurrent landing refuses the
request before any merge, audit or checkout effects. No unsafe fallback/retry.
The repository agent skill now requires this path for spec merges. This is a
workflow check, not a claim that the server elaborates arbitrary Lean: raw
refresh retains its ordinary CLI behavior.

CheckedMerge.guard_matching/guard_eq_old prove accepted plans are the old plans;
guard_unchecked is unconditional identity; guard_moved produces a batchless,
server-action-free refusal. These use only propext (unchecked uses no axioms).
Existing planner definitions, theorem statements and Spec definitions are untouched.

The box audit also promoted failed rc3/4 nodes, causing green self-comparisons.
It now retains the last GOOD baseline on failure or incomparable toolchains;
rc4 is explicitly red/incomparable. Its five-case regression runs the real
script and checks nodes, declarations, at marker and public verdict history:
repeated1784 failures always compare from1781; only clean1786 advances.
This does not retroactively certify an already poisoned box baseline: use the
direct1781 comparison above to establish the repaired baseline explicitly.

Private-daemon tests run real LeanFacts on a small two-head Lean store, loaded
and mapped: changed theorem refuses before merge; unchanged statements merge;
a landing after the check invalidates the witness; malformed/duplicate witnesses
refuse. Refusals preserve objects/log and the target; commit refusals preserve
the audit too. The existing status cache is primed before taking exact workspace
metadata snapshots. Unsupported client/server cases refuse before checkout.
The test is now in the mandatory fuzz regression runner.

Final gates: all1179 jobs;11155/173 exact with zero changed/approved/meaning;
standard axioms; no_sorry_text0;TCB94/124;boxbaseline5casesPASS;installfreshnessPASS;
mandatoryfuzz22passed/1expectedtextgate/0failed, including checked_refresh_gate.
