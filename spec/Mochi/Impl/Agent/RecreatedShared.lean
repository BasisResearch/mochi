import Mochi.Impl.Agent.Cli

/-! Share the new tree's live-file enumeration across the base-file scan.
The original first-match behavior, order, duplicates, and lenient-tree rules
are unchanged, including conflicted trees and malformed operation lists. -/
namespace Mochi.Impl.Agent

@[noinline] def recreatedShared (baseTops newTops : List Tree.Op) : List (List String) :=
  let now := liveKeys newTops
  (liveKeys baseTops).filterMap fun x =>
    match now.find? fun q => q.2 == x.2 with
    | some y => if y.1 == x.1 then none else some x.2
    | none => none

theorem recreatedShared_eq (baseTops newTops : List Tree.Op) :
    recreatedShared baseTops newTops = recreated baseTops newTops := rfl

@[csimp] theorem recreated_eq_shared : @recreated = @recreatedShared := by
  funext baseTops newTops
  exact (recreatedShared_eq baseTops newTops).symm

end Mochi.Impl.Agent
