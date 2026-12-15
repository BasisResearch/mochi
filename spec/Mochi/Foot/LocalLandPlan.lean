import Mochi.Foot.ClientPlan

/-! The one-shot client currently uses the compatibility land planner
(`prov=false`). That planner never reads the flat prefix table. A missing
table therefore need not be constructed before a local land. -/
namespace Mochi.Remote.RdMachine
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Foot

theorem planTableLandKeysU_false_land (tab : Option TabI) (cache : KeyCache)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (ws : String) (ag : Option String) (it : String) (reads : List (List String))
    (json : Bool) (inp : InputB) (S : SnapF) :
    planTableLandKeysU tab cache false rows now
        (.agent (.land ws ag it reads json) inp) S =
      compatibilityPlanU false rows now (.agent (.land ws ag it reads json) inp) S := by
  cases S with
  | mk o ot l rd =>
    cases rd <;>
      simp [planTableLandKeysU, isLand, keyLandSnapshot, planTableLandU,
        planNativeTableU, compatibilityPlanU, guardStateHash, Except.map, SnapF.bytes]

end Mochi.Remote.RdMachine

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

theorem clientPlanTab_false_land (tab : Option TabI)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (ws : String) (ag : Option String) (it : String) (reads : List (List String))
    (json : Bool) (inp : InputB) (S : RdMachine.SnapF) :
    clientPlanTab tab false rows now (.agent (.land ws ag it reads json) inp) S =
      clientPlanTab none false rows now (.agent (.land ws ag it reads json) inp) S := by
  unfold clientPlanTab
  rw [RdMachine.planTableLandKeysU_false_land,
    RdMachine.planTableLandKeysU_false_land]

#print axioms RdMachine.planTableLandKeysU_false_land
#print axioms clientPlanTab_false_land
end Mochi.Foot
