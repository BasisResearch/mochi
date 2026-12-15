import Mochi.Impl.Agent.Cli
import Mochi.Remote.WsNewB

/-!
# A read-only view of main's heads (C31-G7-head-view)

`workspace new NAME --base head --view` checks out the files a `--base head` would
check out, without landing the merge change that one lands. Three scripts on the
box -- `mochi-statements`, `mochi-build-cache` and `mochi-lean-versions` -- want
exactly that: the files of head, read-only, on every landing. Today they move
`main` on every run.

## What it is, and how it is stated

`Cli.headWorkspace`'s several-heads branch already builds the post-merge state
**purely** -- `d1 := (⟨o,l⟩ : Disk).performAll a1`, then `FState.load d1.objs
d1.log` -- before committing it, and ends in `mergeThen json a1 (checkoutActs …)`,
where `mergeThen json a1 r = if exitOf r == some exitOk then noOut json a1 ++ r
else r`. So the merge's append is a **prefix** of the action list.

What a view cannot share is the marker. `checkoutActs` writes
`marker.render` into `WS/.mochi/base`, puts `marker.toJ` in the report and in the
`workspace_new` event, and **every `Base` round-trips** through
`Base.render`/`Base.parse` -- so a marker nothing can be based on is not a `Base`,
and the two action lists cannot be identical. They differ at the marker and
nowhere else, which is what `headMark` makes precise: one definition, with the
marker and whether to commit as parameters. `headWorkspace` is `headMark` at
`Marker.ofBase` with `commit := true` (`headWorkspace_eq`, by `rfl`), and
`headView` is `headMark` at `viewMarker` with `commit := false`.

## What is not proved here, and where it lives instead

That `Base.parse` refuses `viewMark` is **asserted by the shell and tested**, not
proved: `String.splitOn` is `Init/Data/String/Legacy.lean`'s, carries no theorems
anywhere in the toolchain, and the pieces it recurses through (`atEnd`, `next`,
`extract`, `get`) have none either, so no tactic but `native_decide` closes even
`Base.parse [] = none` -- and that fails the axiom gate. Migrating `Base.parse`
onto the modern pattern API, proved equal, is its own item (C31-G7-base-parse-bridge).
Until then the rejection is a trusted-shell fact with an end-to-end test behind
it (`tools/head_view_test.sh`), the same shape as `RdTables.Written`,
`Foot.RowsFor` and `Fast.TabIFor`: a certificate the shell establishes and the
spec reasons from.
-/

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge.Json Mochi.Remote.WsNewB

/-- **One head: the view and `--base head` are the same checkout of the same
state, differing only in the marker.** Neither appends anything. -/
theorem headView_single (inp : Input) (json : Bool) (n : String) (o l : Bytes) (st : FState)
    (f : ChangeId) (hf : st.frontier = [f]) :
    headView inp json n o l st
        = checkoutMark inp.now json n st (st.changeView f) (wsDir n) (viewMarker [f]) ∧
      headWorkspace inp json n o l st
        = checkoutMark inp.now json n st (st.changeView f) (wsDir n) (.ofBase (.change f)) := by
  refine ⟨?_, ?_⟩
  · unfold headView; rw [hf]
  · unfold headWorkspace; rw [hf]; exact (checkoutMark_ofBase _ _ _ _ _ _ _).symm

/-- **Several heads: `--base head` is the merge's append followed by exactly the
view's checkout**, differing only in the marker. `mergeThen` puts the batch in
front on success and drops it whole otherwise, so what follows it is the same
expression the view is. -/
theorem headWorkspace_view (inp : Input) (json : Bool) (n : String) (o l : Bytes)
    (st st1 : FState) (a b : ChangeId) (bs : List ChangeId) (hv : st.frontier = a :: b :: bs)
    (ha : snapAppends (mergeBatch n o l) = true)
    (hs : mergedState o l (mergeBatch n o l) = .ok st1) :
    headWorkspace inp json n o l st
        = mergeThen json (mergeBatch n o l)
            (checkoutMark inp.now json n st1 (st1.changeView st.nextChange) (wsDir n)
              (.ofBase (.change st.nextChange))) ∧
      headView inp json n o l st
        = checkoutMark inp.now json n st1 (st1.changeView st.nextChange) (wsDir n)
            (viewMarker st.frontier) := by
  refine ⟨?_, ?_⟩
  · unfold headWorkspace
    rw [hv]
    show (if !snapAppends (mergeBatch n o l) then _ else
      match mergedState o l (mergeBatch n o l) with
      | .error e => failA json e
      | .ok s => mergeThen json (mergeBatch n o l)
          (checkoutActs inp.now json n s (s.changeView st.nextChange) (wsDir n)
            (.change st.nextChange))) = _
    rw [ha]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]
    rw [checkoutMark_ofBase]
  · unfold headView
    rw [hv]
    show (if !snapAppends (mergeBatch n o l) then _ else
      match mergedState o l (mergeBatch n o l) with
      | .error e => failA json e
      | .ok s => checkoutMark inp.now json n s (s.changeView st.nextChange) (wsDir n)
          (viewMarker (a :: b :: bs))) = _
    rw [ha]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs, ← hv]

/-! ## A view appends nothing -/

theorem checkoutOutMark_notAppend (json : Bool) (ws dir : String) (m : Marker) (n : Nat)
    (c : List (List String)) : (checkoutOutMark json ws dir m n c).all notAppend = true := by
  unfold checkoutOutMark
  split <;> simp [notAppend, outJ, say]

theorem checkoutMark_notAppend (now : Nat) (json : Bool) (ws : String) (st : FState) (v : FView)
    (dir : String) (m : Marker) : (checkoutMark now json ws st v dir m).all notAppend = true := by
  unfold checkoutMark
  dsimp only
  simp only [List.all_append, List.all_cons, List.all_nil, List.all_flatMap, fileActs_notAppend,
    checkoutOutMark_notAppend, safeWrite_notAppend, Bool.and_true, Bool.true_and]
  simp [notAppend, event]

theorem failA_notAppend (json : Bool) (msg : String) : (failA json msg).all notAppend = true := by
  unfold failA
  split <;> simp [notAppend, outJ]

/-- **A view makes no store append.** Nothing it does enters `.mochi/objects` or
`.mochi/log`; the `workspace_new` event it records is an `appendAfter` to
`.mochi/events.jsonl`, which `notAppend` admits and which is not `main`. -/
theorem headView_no_append (inp : Input) (json : Bool) (n : String) (o l : Bytes) (st : FState) :
    (headView inp json n o l st).all notAppend = true := by
  unfold headView
  cases hv : st.frontier with
  | nil =>
    dsimp only
    split
    · exact failA_notAppend _ _
    · split
      · exact failA_notAppend _ _
      · exact checkoutMark_notAppend _ _ _ _ _ _ _
  | cons a as =>
    cases as with
    | nil => exact checkoutMark_notAppend _ _ _ _ _ _ _
    | cons b bs =>
      dsimp only
      split
      · exact failA_notAppend _ _
      · split
        · exact failA_notAppend _ _
        · exact checkoutMark_notAppend _ _ _ _ _ _ _

#print axioms checkoutMark_ofBase
#print axioms headView_single
#print axioms headWorkspace_view
#print axioms headView_no_append

end Mochi.Impl.Agent
