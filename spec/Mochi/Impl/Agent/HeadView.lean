import Mochi.Impl.Agent.Cli
import Mochi.Remote.WsNewB

namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge.Json Mochi.Remote.WsNewB

/-- **One head: the view and `--base head` are the same checkout of the same
state, differing only in the marker.** Neither appends anything. -/
theorem headView_single (inp : Input) (json : Bool) (n : String) (st : FState)
    (f : ChangeId) (hf : st.frontier = [f]) :
    headView inp json n st
        = checkoutMark inp.now json n st (st.changeView f) (wsDir n) (viewMarker [f]) ∧
      headWorkspace inp json n st
        = checkoutMark inp.now json n st (st.changeView f) (wsDir n) (.ofBase (.change f)) := by
  refine ⟨?_, ?_⟩
  · unfold headView; rw [hf]
  · unfold headWorkspace; rw [hf]; exact (checkoutMark_ofBase _ _ _ _ _ _ _).symm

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

theorem headView_no_append (inp : Input) (json : Bool) (n : String) (st : FState) :
    (headView inp json n st).all notAppend = true := by
  unfold headView
  split
  · exact checkoutMark_notAppend ..
  · exact failA_notAppend ..

#print axioms checkoutMark_ofBase
#print axioms headView_single
#print axioms headView_no_append

end Mochi.Impl.Agent
