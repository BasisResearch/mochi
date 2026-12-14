# Resolve transactions and recovery (C27-R-resolve-ux)

The resolve command now refuses an unsuccessful candidate before its batch reaches
the WAL. It also requires the workspace base to include every landed writer of a
named or edited file. A rejected resolution changes neither the store nor the
workspace, including events, read marks, and the base marker.

Refresh saves the exact file bytes it received as
.mochi/conflicts/PATH.workspace-N, alongside the existing change-numbered sides.
The base number in the filename keeps a later refresh from replacing an earlier
recovery copy. Flagged land replies explain that refresh is required before
resolving and give the side-file location. The instruction is present on retries
as well. These recovery writes use per-file reads in mapped mode.

A private repository at source head 1163 reproduced two problems:

| Action from Bob's unrefreshed base | Original 1163 | New policy |
|---|---|---|
| Amend Bob's conflicted file, resolve F1 L3 | Exit 5, change 4 committed, new L4 flag | Exit 5, no store or workspace change |
| Empty the file, resolve F1 L3 | Exit 0; next refresh restores Alice's content | Exit 5, no change |
| Empty the file, resolve only L3 | Same false success and restored Alice content | Exit 5; edited file keys are checked too |
| Refresh, deliberately resolve to an empty file | Exit 0, empty choice retained | Exit 0, empty choice retained |

Both failures are present in the unchanged reference planner. The change adds
explicit admission rules and leaves that planner and its theorem statements
intact. No divergence between a proved optimization and its reference was
established.

Gates's precise observation of a nonempty Bob version disappearing with only
a.txt.2 present was not reproduced on 1163: the direct local and loaded fixtures
retained both numbered versions. The blind-resolution variant above is directly
reproduced. The new byte-exact recovery copy protects the workspace input
independently of the numbered-side enumeration. This distinction is intentional;
the evidence does not claim an exact reproduction of the missing a.txt.3 report.

The new modules prove:

- ResolveAtomic.failed_no_effects and accepted: an unsuccessful new resolve has
  no batch, server events, or workspace writes; admitted plans retain the original
  complete result. make_success preserves the local make-function on success.
  reference_success identifies the existing callback's closed-item test.
- ResolveSeen.covered_iff, targets_named, targets_written, guard_eq_old and
  accepted: every landed writer of named and newly edited file keys is included
  in the workspace base. Only the candidate's compact objects are decoded.
  covered_eq, guard_agrees and reads_eq_loaded preserve the rule across agreeing
  loaded and mapped reads. coveredUnique_eq and loadedReads_eq justify checking
  each file once and sharing one writer index for the request.
- ResolveSides.ownB_eq and ownB_contains: recovery writes contain the exact
  request bytes, including invalid UTF-8 and NULs. extrasL_eq and addL_eq avoid
  converting the whole local workspace to arrays. extras_notAppend, add_batch,
  add_server and appendReply_prefix retain the store batch, server events and
  original reply order; prependReply_suffix places recovery writes before the
  original workspace writes. A failed recovery write therefore cannot replace
  the working file or advance its base. forReq_failed covers the connection-at-a-time
  HTTP interpreter, which now applies the same admission rules. makeA_eq
  retains head 1173's local byte-array store path with exactly the same policy.
- ResolveSidesRd.extras_eq and add_eq: identical recovery actions from per-key
  mapped reads, under the existing read agreement and state invariant.

All 51 new theorems use only propext, Classical.choice and Quot.sound. No new trusted entry,
primitive, axiom, kernel bypass, or state-validity premise is introduced.
All existing pure source files are byte-identical to the official 1175 checkout;
the four pure modules are additions. Main and Mochid select the new policies
before the existing commit protocol.

The regression is tools/remote/resolve_atomic_test.py. It runs private local,
loaded-loopback, mapped-loopback and connection-at-a-time HTTP repositories.
Its failed, blind, blind-landing-only, sides, fresh-empty, retry-sides and
backup-error cases also run with binary files and nested paths: eight runs,
113 checks each, 904 checks total, zero mismatches.

All 23 runtime, build and hygiene gates passed, including the Mochi workflow
suite, both HTTP modes, typed resolve, retries, crash recovery, limits, footprint
reuse, read-after-land freshness, refresh rows, text scanner and TCB checks.
The workflow suite ran with MOCHI_TEST_EXPORT=0: the unrelated Git-export
fixture was excluded. Historical invalid-tree fixtures now use explicit core
commands; repairing them requires resolving file IDs, refreshing, then resolving
the remaining landing IDs. Failed user resolves no longer create those states.

Validation results are recorded in C27-R-resolve-ux-evidence.json.

The exact matching-head 1175 declaration audit preserves all 8,701 existing
theorem statements and 173 spec definitions, adds 51 theorems, and reports
meaning_exact=true with no changed or approved meanings. The final native
build and all 23 integrated gates passed.
