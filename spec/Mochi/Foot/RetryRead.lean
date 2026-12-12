import Mochi.Foot.LandRead

/-! A retry search that decides exact/no-match cases from reads and
requests the existing P4/history path at its first ambiguous candidate.
Every decided answer preserves the original search order for any prefix
callback. -/
namespace Mochi.Foot.RetryRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def candidate (c : CObj) (ag it : String) (b : Base) : Bool :=
  c.info.agent == ag && c.info.intent == it && c.deps == baseDeps b

def pred (st : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files W : WorkspaceB) (i : ChangeId) : Bool :=
  match st.changes[i]? with
  | none => false
  | some c => candidate c ag it b &&
    match viewFilesB (st.changeView i) with
    | none => false
    | some F => eqWB F W || (p4ShapeB F W && p4LandedOnB st (pre i) i b files)

theorem pred_find (st : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files : WorkspaceB) : st.main.toList.find? (pred st pre ag it b files (mkWorkspaceB files)) =
      priorLandingWB st pre ag it b files := by
  unfold priorLandingWB pred candidate
  dsimp only
  congr 1
  funext i
  cases st.changes[i]? with
  | none => rfl
  | some c => cases viewFilesB (st.changeView i) <;> rfl

/-- some none is a proved miss; none requests the history/P4 fallback.
The scan stops at the first candidate whose P4 case is undecided. -/
def go (R : Rd) (ag it : String) (b : Base) (W : WorkspaceB) :
    List ChangeId → Option (Option ChangeId)
  | [] => some none
  | i :: ids =>
    match R.obj i with
    | none => go R ag it b W ids
    | some c =>
      if candidate c ag it b then
        match viewFilesRd R (R.snap i) with
        | none => go R ag it b W ids
        | some F =>
          if eqWB F W then some (some i)
          else if p4ShapeB F W then none
          else go R ag it b W ids
      else go R ag it b W ids

theorem go_sound {R : Rd} {st : FState} (hR : R.Agrees st)
    (pre : ChangeId → Option FState) (ag it : String) (b : Base) (files : WorkspaceB) :
    ∀ ids, (∀ i ∈ ids, i ∈ st.main.toList) → ∀ answer,
      go R ag it b (mkWorkspaceB files) ids = some answer →
      ids.find? (pred st pre ag it b files (mkWorkspaceB files)) = answer
  | [], _, answer, hr => by cases hr; rfl
  | i :: ids, hm, answer, hr => by
    have ih := go_sound hR pre ag it b files ids (fun j hj => hm j (List.mem_cons_of_mem i hj)) answer
    have hv : viewFilesRd R (R.snap i) = viewFilesB (st.changeView i) := by
      rw [show R.snap i = st.snapAt i from funext (hR.snap i (hm i List.mem_cons_self))]
      exact viewFilesRd_eq hR (st.changeView i) rfl rfl
    rw [List.find?_cons]
    unfold pred
    rw [← hR.obj i]
    simp only [go] at hr
    cases ho : R.obj i with
    | none =>
      simp only [ho, List.find?_cons, Bool.false_eq_true, ite_false] at hr ⊢
      exact ih hr
    | some c =>
      simp only [ho] at hr ⊢
      by_cases hg : candidate c ag it b = true
      · rw [if_pos hg] at hr
        rw [hg, Bool.true_and]
        cases hf : viewFilesRd R (R.snap i) with
        | none =>
          rw [hf] at hr
          rw [← hv, hf]
          exact ih hr
        | some F =>
          rw [hf] at hr
          rw [← hv, hf]
          dsimp only at hr ⊢
          by_cases he : eqWB F (mkWorkspaceB files) = true
          · rw [if_pos he] at hr
            rw [he, Bool.true_or]
            exact Option.some.inj hr
          · have he' := Bool.eq_false_iff.2 he
            rw [if_neg he] at hr
            rw [he', Bool.false_or]
            by_cases hp : p4ShapeB F (mkWorkspaceB files) = true
            · rw [if_pos hp] at hr
              cases hr
            · have hp' := Bool.eq_false_iff.2 hp
              rw [if_neg hp] at hr
              rw [hp', Bool.false_and]
              exact ih hr
      · have hg' := Bool.eq_false_iff.2 hg
        rw [if_neg hg] at hr
        rw [hg', Bool.false_and]
        exact ih hr

def find (R : Rd) (ag it : String) (b : Base) (files : WorkspaceB) : Option (Option ChangeId) :=
  go R ag it b (mkWorkspaceB files) R.main.toList

/-- Every decided answer is the original retry search's answer, for any
legacy pre-landing callback. No prefix state is built by the read path. -/
theorem find_sound {R : Rd} {st : FState} (hR : R.Agrees st)
    (pre : ChangeId → Option FState) (ag it : String) (b : Base) (files : WorkspaceB)
    (answer : Option ChangeId) (hr : find R ag it b files = some answer) :
    priorLandingWB st pre ag it b files = answer := by
  rw [← pred_find]
  have h := go_sound hR pre ag it b files R.main.toList (by simpa [hR.main]) answer hr
  simpa only [hR.main] using h

end Mochi.Foot.RetryRd
