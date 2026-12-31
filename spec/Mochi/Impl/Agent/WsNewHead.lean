import Mochi.Impl.Agent.WorkspaceCheckout
import Mochi.Impl.Agent.ExitsKnown

/-! # C4 for `workspace new --base head`
The workspace is based on the sole root. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- **C4 for `workspace new --base head`, the single-head case.** `wsNew_actions` covers
`--base N` only (it has `base = some i` as a hypothesis); this is the head form, the one
agents actually use. With one head the command IS the checkout of that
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


end Mochi.Impl.Agent
