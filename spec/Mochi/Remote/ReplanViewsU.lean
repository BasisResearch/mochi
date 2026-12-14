import Mochi.Remote.ReplanViews
import Mochi.Remote.ReplanViewsLoaded
import Mochi.Remote.ReplanPreparedU

/-!
# The daemon's planner memo, with the overlap-only gate

`ReplanViews.guardedU` and `ReplanViewsLoaded.guardedU` are the two planners
`mochid` composes, with `ReplanPrepared.mkU` in place of `ReplanPrepared.mk`.
Everything about the memo, the warmed tree views and the tree guard is
unchanged; only the land request is planned through the `U` path.
-/

namespace Mochi.Remote.ReplanViews

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- `guarded` through `ReplanPrepared.mkU`. -/
def guardedU (m : Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan × Memo :=
  let w := warm m.views (if prov then keys req S else [])
  let res := ReplanPrepared.mkU (TreeScene.readers w) m.old.align prov rows kept tab now req S
  let chk := TreeGuardMemo.guard m.old.trees (TreeGate.checkedReqB req) (RepairGate.baseReqB req) S.st res.1
  (chk.1, ⟨⟨res.2, chk.2⟩, w⟩)

theorem guardedU_eq {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT)
    (hpl : ∀ i : InputB, PLAgreesB i.files) :
    (guardedU m prov rows kept tab now req S).1 =
      RepairGate.guardB req S (mkOfResolveCTU prov rows kept tab now req S) := by
  simp only [guardedU, TreeGuardMemo.guard_eq h.1.2,
    ReplanPrepared.mkU_eq _ (TreeScene.readers_good (warm_sound h.2 _)) h.1.1 _ _ _ _ _ _ _ hpl,
    RepairGate.guardB]

theorem guardedU_sound {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    Sound (guardedU m prov rows kept tab now req S).2 :=
  ⟨⟨ReplanPrepared.mkU_sound _ (TreeScene.readers_good (warm_sound h.2 _)) h.1.1 prov rows kept tab now req S,
      TreeGuardMemo.guard_sound h.1.2 _ _ _ _⟩, warm_sound h.2 _⟩

end Mochi.Remote.ReplanViews

namespace Mochi.Remote.ReplanViewsLoaded

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

/-- `guarded` through `ReplanViews.guardedU`. -/
def guardedU (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    Plan × ReplanViews.Memo :=
  match req with
  | .agent (.status ws j) inp =>
    let r := LoadedStatus.cached m.old prov rows kept tab now req S
    (r.1, ⟨r.2, m.views⟩)
  | _ => ReplanViews.guardedU m prov rows kept tab now req S

theorem guardedU_eq (m : ReplanViews.Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    guardedU m prov rows kept tab now req S = ReplanViews.guardedU m prov rows kept tab now req S := by
  cases req with
  | agent cmd inp =>
    cases cmd <;> try rfl
    rename_i ws j
    exact guarded_eq m prov rows kept tab now (.agent (.status ws j) inp) S
  | other r => rfl

end Mochi.Remote.ReplanViewsLoaded
