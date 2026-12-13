import Mochi.Remote.ReplanViews
import Mochi.Remote.LoadedStatus

/-! Keep the concurrent loaded-status specialization when composing the new
preparation memo. The whole result, including cache state, is unchanged. -/
namespace Mochi.Remote.ReplanViewsLoaded
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def guarded (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan × ReplanViews.Memo :=
  match req with
  | .agent (.status ws j) inp =>
    let r := LoadedStatus.cached m.old prov rows kept tab now req S
    (r.1, ⟨r.2, m.views⟩)
  | _ => ReplanViews.guarded m prov rows kept tab now req S

theorem guarded_eq (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    guarded m prov rows kept tab now req S = ReplanViews.guarded m prov rows kept tab now req S := by
  cases req with
  | agent cmd inp =>
    cases cmd <;> try rfl
    rename_i ws j
    simp only [guarded, LoadedStatus.cached_eq, ReplanViews.guarded,
      ReplanCache.guarded, ReplanPrepared.mk, ReplanDelta.mk, ReplanMemo.mk]
    cases hs : S.st <;> cases prov <;> simp [ReplanViews.keys, hs, ReplanViews.warm]
  | other r => rfl

#print axioms guarded_eq
end Mochi.Remote.ReplanViewsLoaded
