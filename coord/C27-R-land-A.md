# Land A: frames closed; unrestricted state premise has a counterexample

Update2026-12-16: Kiran approved exactly the load-coherence premise and removal of refusalUnproved. The coherent whole-command proof is now complete; final validation/publication is recorded in [the approved proof report](C27-R-approved-C3-land-A.md). The unrestricted-state counterexample below remains valid and explains the premise.

codex-s4p2, 2026-12-16; base 1781; tests's 1696/1697 handoff.

`doSnapshot_batch_frames` is proved. Removing land's `refusalUnproved`
exclusion from the existing `refusal_has_no_effect` statement is nevertheless
false: `runAOn` accepts `o`, `l` and `st` independently. Its type does not say
that `FState.load o l = .ok st`. The executable witness below returns exit 1
while retaining both store appends. No existing statement or exclusion was
changed, and this report does not claim land's A is closed.

## What checks in the kernel

| theorem | scope |
| --- | --- |
| `doSnapshot_batch_frames` | Every successful snapshot emits exactly an object frame, encoded record frames and stdout. No state invariant or hash-collision premise. |
| `doSnapshot_batch_load` | Given the existing load equation, performing the batch reloads to exactly `st.extend` on its payloads; includes extension errors. |
| `appendedTo_of_noEffect` | NoEffect implies no appended bytes for any file. |
| `landWith_refusal_no_effect_of_report` | Carries the handoff's existing report-success and ExtraOkFlagged premises through `landWith`. |
| `landChecked_refusal_no_effect_of_report` | Carries the same premises through `landChecked`, including the mode step. An append-free refusal bypasses that step. |
| `retryActs_refusal_no_effect` | A retry refusal has no effect, for ExtraOkFlagged extras. No report-success or load premise. |

The frames proof handles each successful leaf explicitly: take the pair's
second equality as `he`, rewrite the goal by `← he`, then supply the existential
witnesses. It does not depend on implicit substitution by `obtain ⟨_, rfl⟩`.

These proofs do not discharge the report-success premise by assuming it.
It remains visibly in the two `_of_report` statements, as in the already
landed `land_refusal_no_effect_of_report`. They are partial composition facts,
not a replacement for A's whole-command conclusion.

## Executable counterexample to the requested extension of A

Run from `spec/`:

```
lake env lean --run ../tools/land_a_state_separation.lean
```

This performs no actions and writes no store. It constructs one four-byte file
`a`, empty actual store bytes, and an unrelated synthetic state:

1. Build a synthetic change 2 holding `a = old\n`, inode 1 and line id 2.
2. Set `nextChange = 2` and `main = #[2, 3]`; add change 3 with dependencies
   `[2, 3]`. Its self dependency is intentional: arbitrary states are allowed
   by `runAOn`'s argument type, with no invariant premise. The frontier is empty.
3. Supply workspace `a = new\n` and base `head\n`. The initial retry lookup
   finds nothing because change 2 still holds the old bytes.
4. Call the WHOLE command `runAOn (.land "worker" none "edit" [] true)` with
   `o = []`, `l = []`, and that state.

The snapshot reads the actual bytes, so it creates and lands change 1, using
inode 1 and line id 2. The check extends the independent supplied state: the
reused line id updates change 2's observed bytes and its retry recognizer now
finds change 2. It therefore keeps the candidate actions. The report loads the
actual candidate bytes, whose last landing is 1, and refuses the requested cid 2:

```
{"ok":false,"error":"change 2 is not the last landing","exit":1}
```

`exitOf actions = some exitFailed`, `refusalCode exitFailed = true`, and
`(appendsOf actions).map (·.1) = [objFile, logFile]`. Thus the requested
unrestricted land conclusion `NoEffect actions` fails. All five witness checks
pass, including the coherent control: the identical command/input with the
actual empty-store state succeeds and retains its expected two appends.

This is FINITE EXECUTABLE evidence, not a kernel-checked counterexample theorem.
The six general theorems above are kernel checked. No admission or axiom is
used to turn the executable witness into a logical premise.

This does not establish production reachability or a new runtime bug. Normal
callers load their state. It establishes that the requested extension does not
follow for the arguments quantified by the current statement. Also, the
handoff's main-last proof only covers the report's first check: reportDataOn
can additionally fail on a missing change or an engine-replay refusal. Those
checks need their own derived store facts, not just a framed-batch shape.

## Decision recorded for Kiran; default already followed

Preserve every existing statement and `ACmd.refusalUnproved` exactly. Publish
the valid bridge/composition proofs and witness, and leave the whole land cell
open. Do not add an unapproved premise or change planner behavior in a proof job.

Proposed next statement boundary (NOT a declaration in this change): either
state land's final A at `runA`, the whole entry that loads its own state, or
approve the explicit coherence premise `FState.load o l = .ok st` for a
`runAOn` theorem. In the latter case the proposed land instance is:

```lean
theorem land_refusal_no_effect (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (json : Bool) (inp : Input) (o l : Bytes) (st : FState)
    (hl : FState.load o l = .ok st) (n : Nat)
    (hx : exitOf (runAOn (.land ws ag it rd json) inp o l st) = some n)
    (hr : refusalCode n = true) :
    NoEffect (runAOn (.land ws ag it rd json) inp o l st)
```

The coherence equation links independently supplied inputs; it does not assert
that the report succeeds. A proof must still derive report success, including
its engine-replay check. Its sufficiency is proposed, not claimed proved here.
The existing theorem should remain unchanged; adding a separate approved
coherent-entry theorem avoids weakening its other command cases.

For that future proof, split the snapshot-batch guard first. The existing
`_of_report` premise is unconditional on the supplied actions and cannot follow
from load coherence for EVERY call: an invalid workspace may refuse before any
batch, leaving an unchanged store whose report for a fresh cid correctly errors.
That branch is already reply-only. Derive report success only in the successful
batch branch, then use the conditional composition there. The extra premises
should come from the load/replay facts, not from assuming the report is ok.

## Incoming compatibility issue repaired

The intermediate 1781-to-1785 comparison found seven incoming RefreshFlat
statement changes. P5 repaired them in 1786 (C27-R-mapped-refresh-p5-statement-compat
is done). Its [compatibility gate](C27-R-mapped-refresh-p5-compat-statements.json)
checks 11,134 existing statements and 173 Spec definitions with zero changed
statements or meanings. The final merged base includes that repair. This patch
edits neither RefreshFlatPlan nor RetreatTab. The older red receipt is retained
as historical evidence, not an outstanding failure of this patch.

## Validation

Final validation against an untouched snapshot of the actual merged base: 1786. Six new lemmas use only
`propext`, `Classical.choice`, and `Quot.sound`. Full statement gate passes:
existing statements/spec definitions unchanged; meaning_exact true.
`nice lake build`, native client/daemon and leanfacts builds pass;
no_sorry_text 0, TCB and board checks pass. Executable state-separation witness:
5/5 checks pass. Mandatory gate: fuzz regressions: building current mochi and mochid (6 Lean threads); fuzz regressions: 21 passed, 1 still failing as expected, 0 failed.

The historical 1781-to-1785 comparison reports seven incoming RefreshFlat
statement changes, matching P5's recorded compatibility item. That red receipt
is retained separately; the clean final gate isolates this patch against its
untouched actual base. No RefreshFlat or RetreatTab source is edited here.

The existing `refusal_has_no_effect` theorem and `ACmd.refusalUnproved`
definition remain unchanged. Land's whole A cell remains open pending the
recorded statement-boundary decision. See C27-R-land-A-evidence.json.
