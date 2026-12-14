import Mochi.Foot.UntouchedRead

namespace Mochi.Foot.UntouchedRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

def retryPred (st : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files W : WorkspaceB) (i : ChangeId) : Bool :=
  match st.changes[i]? with
  | none => false
  | some c => RetryRd.candidate c ag it b &&
    (let F := viewFilesAnyBA st (st.changeView i)
     eqWB F W || (p4ShapeB F W && p4LandedOnB st (pre i) i b files))

theorem retryPred_find (st : FState) (pre : ChangeId → Option FState) (ag it : String)
    (b : Base) (files : WorkspaceB) :
    st.main.toList.find? (retryPred st pre ag it b files (mkWorkspaceB files)) =
      priorLandingWBU st pre ag it b files := by
  unfold priorLandingWBU retryPred RetryRd.candidate
  dsimp only
  congr 1
  funext i
  cases st.changes[i]? <;> rfl

/-- A decided miss or exact retry. Ambiguous P4 candidates retain the bounded
compatibility planner, in the original search order. -/
def retryGo (get : Nat → Option ChangeKeys) (R : Rd) (ag it : String) (b : Base)
    (W : WorkspaceB) : List ChangeId → Option (Option ChangeId)
  | [] => some none
  | i :: ids =>
    match get i with
    | none => retryGo get R ag it b W ids
    | some m =>
      if m.info.agent == ag && m.info.intent == it && m.deps == baseDeps b then
        let F := RefreshRd.viewFilesAnyB R (some i)
        if eqWB F W then some (some i)
        else if p4ShapeB F W then none
        else retryGo get R ag it b W ids
      else retryGo get R ag it b W ids

theorem retryGo_sound {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (get : Nat → Option ChangeKeys) (hg : ∀ i, get i = (R.obj i).map changeKeys)
    (pre : ChangeId → Option FState) (ag it : String) (b : Base) (files : WorkspaceB) :
    ∀ ids answer, retryGo get R ag it b (mkWorkspaceB files) ids = some answer →
      ids.find? (retryPred st pre ag it b files (mkWorkspaceB files)) = answer
  | [], answer, hr => by cases hr; rfl
  | i :: ids, answer, hr => by
    have ih := retryGo_sound hR I get hg pre ag it b files ids answer
    have hv : (RefreshRd.viewFilesAnyB R (some i)).toW =
        (viewFilesAnyBA st (st.changeView i)).toW := by
      rw [RefreshRd.viewFilesAnyB_eq hR I, viewFilesAnyBA_eq]
    have he : eqWB (RefreshRd.viewFilesAnyB R (some i)) (mkWorkspaceB files) =
        eqWB (viewFilesAnyBA st (st.changeView i)) (mkWorkspaceB files) := by
      rw [eqWB_eq, eqWB_eq, hv]
    have hs : p4ShapeB (RefreshRd.viewFilesAnyB R (some i)) (mkWorkspaceB files) =
        p4ShapeB (viewFilesAnyBA st (st.changeView i)) (mkWorkspaceB files) := by
      rw [p4ShapeB_eq, p4ShapeB_eq, hv]
    rw [List.find?_cons]
    unfold retryPred
    rw [← hR.obj i]
    simp only [retryGo, hg i] at hr
    cases ho : R.obj i with
    | none =>
      simp only [ho, Option.map_none, Bool.false_eq_true, ite_false] at hr ⊢
      exact ih hr
    | some c =>
      simp only [ho, Option.map_some, changeKeys] at hr ⊢
      by_cases hc : (c.info.agent == ag && c.info.intent == it && c.deps == baseDeps b) = true
      · rw [if_pos hc] at hr
        rw [show RetryRd.candidate c ag it b = true from hc, Bool.true_and]
        rw [he, hs] at hr
        by_cases hw : eqWB (viewFilesAnyBA st (st.changeView i)) (mkWorkspaceB files) = true
        · rw [if_pos hw] at hr
          rw [hw, Bool.true_or]
          exact Option.some.inj hr
        · rw [if_neg hw] at hr
          rw [Bool.eq_false_iff.2 hw, Bool.false_or]
          by_cases hp : p4ShapeB (viewFilesAnyBA st (st.changeView i)) (mkWorkspaceB files) = true
          · rw [if_pos hp] at hr
            cases hr
          · rw [if_neg hp] at hr
            rw [Bool.eq_false_iff.2 hp, Bool.false_and]
            exact ih hr
      · rw [if_neg hc] at hr
        rw [show RetryRd.candidate c ag it b = false from Bool.eq_false_iff.2 hc, Bool.false_and]
        exact ih hr

def retry (cache : KeyCache) (R : Rd) (ag it : String) (b : Base) (files : WorkspaceB) :
    Option (Option ChangeId) :=
  retryGo (readKeysCache R.obj cache) R ag it b (mkWorkspaceB files) R.main.toList

theorem retry_sound {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (cache : KeyCache) (hc : cache.Valid R) (pre : ChangeId → Option FState)
    (ag it : String) (b : Base) (files : WorkspaceB) (answer : Option ChangeId)
    (hr : retry cache R ag it b files = some answer) :
    priorLandingWBU st pre ag it b files = answer := by
  rw [← retryPred_find]
  have H := retryGo_sound hR I (readKeysCache R.obj cache)
    (congrFun (KeyCache.read_eq cache R hc)) pre ag it b files R.main.toList answer hr
  simpa only [hR.main] using H

end Mochi.Foot.UntouchedRd
