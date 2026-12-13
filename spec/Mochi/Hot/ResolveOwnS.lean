import Mochi.Hot.ResolveOwn
import Mochi.Hot.ResolveS

/-! Preserve the indexed edited-change reply in its original compilation unit;
empty-edit replies reuse RC's shortcuts before constructing declaration views. -/
namespace Mochi.Impl.Agent.ResolveOwnS
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

@[nospecialize] def reply (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) : List Action :=
  if (match rep with | .ok (_, c, _) => c.edits.isEmpty | .error _ => false) then
    landReplyOfOE inp json ws dir cid extra dropped retry rep
  else ResolveOwn.reply inp json ws dir cid extra dropped retry rep

theorem reply_eq (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (dropped : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change R × Report)) :
    reply inp json ws dir cid extra dropped retry rep =
      landReplyOfO inp json ws dir cid extra dropped retry rep := by
  unfold reply
  simp only [landReplyOfOE_eq, ResolveOwn.reply_eq, ite_self]

#print axioms reply_eq
end Mochi.Impl.Agent.ResolveOwnS
