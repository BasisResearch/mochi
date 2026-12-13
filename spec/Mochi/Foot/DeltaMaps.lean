import Mochi.Foot.LandState

namespace Mochi.Foot.LandState
open Mochi Mochi.Impl Mochi.Impl.Fast

/-- Group the new change's line edits once, preserving the original key and
override order, including for inputs with repeated operation ids. -/
def newOpMapGrouped (o : CObj) : Std.HashMap Nat COp :=
  let groups := FState.groupLines o.edits
  (keysOf o).foldl (fun m p => addOpMap o.id (groups.getD p []) 0 m) {}

theorem newOpMapGrouped_eq (o : CObj) : newOpMapGrouped o = newOpMap o := by
  unfold newOpMapGrouped newOpMap
  simp only [FState.groupLines_getD]
  rfl

@[csimp] theorem newOpMap_eq_grouped : @newOpMap = @newOpMapGrouped := by
  funext o
  exact (newOpMapGrouped_eq o).symm

end Mochi.Foot.LandState
