import Mochi.Impl.Agent.WorkspaceCheckout
import Mochi.Impl.Agent.ExitsKnown

/-! # C4 for `workspace new --base head`

C27-R-spec-family. The coverage table's C4 cell was a ✔ that was narrower than it looked:
`WorkspaceCheckout.wsNew_actions` has `base = some i` as a hypothesis, so it covers
`--base N` and says nothing about `--base head` -- the form agents actually use, and the
one whose multi-head path carried C27-R-refuse-after-append. This closes the single-head
case, where the command IS the checkout of that head's change view.

The multi-head case is here too (`wsNew_heads_actions`/`wsNew_heads_writes`): it lands a
`mergeHeads` change first and checks out the RESULT, so its statement is about the merge
change's own view rather than about any change that existed before the command, and it
carries the batch in front of the checkout -- which is the point, since that batch is what
C27-R-refuse-after-append was about. So C4 now covers every form of `workspace new`. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- **C4 for `workspace new --base head`, the single-head case.** `wsNew_actions` covers
`--base N` only (it has `base = some i` as a hypothesis), so the head form -- the one
agents actually use, and the one whose multi-head path carried the refuse-after-append
bug -- had no intent theorem at all. With one head the command IS the checkout of that
head's change view. -/
theorem wsNew_head_actions (name : String) (j : Bool) (inp : Input) (o l : Bytes)
    (st : FState) (f : ChangeId) (hfr : st.frontier = [f])
    (hn : validWsName name = true) (hf : inp.files.isEmpty = true) (hb : inp.base.isEmpty = true) :
    runAOn (.wsNew name none j) inp o l st
      = checkoutActs inp.now j name st (st.changeView f) (wsDir name) (.change f) := by
  simp only [runAOn, ACmd.json, hn, hf, hb, Bool.not_true, Bool.false_eq_true, Bool.or_self,
    ↓reduceIte, headWorkspace, headCheckoutOf, hfr]

/-- So every byte of that head's checkout is written, by `checkout_writes`. -/
theorem wsNew_head_writes (name : String) (j : Bool) (inp : Input) (o l : Bytes)
    (st : FState) (f : ChangeId) (hfr : st.frontier = [f])
    (hn : validWsName name = true) (hf : inp.files.isEmpty = true) (hb : inp.base.isEmpty = true)
    (W : Workspace) (hco : (st.changeView f).checkout = some W)
    (p : List String) (b : Bytes) (hmem : (p, b) ∈ W) (hp : p.contains ".mochi" = false) :
    Action.write (underDir (wsDir name) p) b ∈ runAOn (.wsNew name none j) inp o l st := by
  rw [wsNew_head_actions name j inp o l st f hfr hn hf hb]
  exact WorkspaceCheckout.checkout_writes inp.now j name st (st.changeView f) (.change f) W hco p b hmem hp


/-- **C4 for `workspace new --base head` on SEVERAL heads.** This is the path
C27-R-refuse-after-append lived on: it lands a `mergeHeads` change and checks out the
RESULT, so the thing to prove is about the merge change's own view, not about any change
that existed before the command. -/
theorem wsNew_heads_actions (name : String) (j : Bool) (inp : Input) (o l : Bytes)
    (st : FState) (f g : ChangeId) (rest : List ChangeId)
    (hfr : st.frontier = f :: g :: rest)
    (hn : validWsName name = true) (hfi : inp.files.isEmpty = true) (hb : inp.base.isEmpty = true)
    (hsnap : snapAppends (Fast.run (.mergeHeads name "merge heads") o l []) = true)
    (st1 : FState)
    (hload : FState.load ((⟨o, l⟩ : Disk).performAll
        (Fast.run (.mergeHeads name "merge heads") o l [])).objs
      ((⟨o, l⟩ : Disk).performAll (Fast.run (.mergeHeads name "merge heads") o l [])).log
        = .ok st1) :
    runAOn (.wsNew name none j) inp o l st
      = noOut j (Fast.run (.mergeHeads name "merge heads") o l [])
        ++ checkoutActs inp.now j name st1 (st1.changeView st.nextChange) (wsDir name)
            (.change st.nextChange) := by
  simp only [runAOn, ACmd.json, hn, hfi, hb, Bool.not_true, Bool.false_eq_true, Bool.or_self,
    ↓reduceIte, headWorkspace, hfr, hsnap, hload, mergeThen, exitOf_checkoutActs,
    beq_self_eq_true]

/-- So every byte of the merge change's checkout is written, even though the command also
lands a change of its own -- the batch in front does not displace the checkout. -/
theorem wsNew_heads_writes (name : String) (j : Bool) (inp : Input) (o l : Bytes)
    (st : FState) (f g : ChangeId) (rest : List ChangeId)
    (hfr : st.frontier = f :: g :: rest)
    (hn : validWsName name = true) (hfi : inp.files.isEmpty = true) (hb : inp.base.isEmpty = true)
    (hsnap : snapAppends (Fast.run (.mergeHeads name "merge heads") o l []) = true)
    (st1 : FState)
    (hload : FState.load ((⟨o, l⟩ : Disk).performAll
        (Fast.run (.mergeHeads name "merge heads") o l [])).objs
      ((⟨o, l⟩ : Disk).performAll (Fast.run (.mergeHeads name "merge heads") o l [])).log
        = .ok st1)
    (W : Workspace) (hco : (st1.changeView st.nextChange).checkout = some W)
    (p : List String) (b : Bytes) (hmem : (p, b) ∈ W) (hp : p.contains ".mochi" = false) :
    Action.write (underDir (wsDir name) p) b ∈ runAOn (.wsNew name none j) inp o l st := by
  rw [wsNew_heads_actions name j inp o l st f g rest hfr hn hfi hb hsnap st1 hload]
  exact List.mem_append_right _
    (WorkspaceCheckout.checkout_writes inp.now j name st1 (st1.changeView st.nextChange)
      (.change st.nextChange) W hco p b hmem hp)

#print axioms wsNew_head_actions
#print axioms wsNew_head_writes
#print axioms wsNew_heads_actions
#print axioms wsNew_heads_writes
end Mochi.Impl.Agent
