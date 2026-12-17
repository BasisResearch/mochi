import Mochi.Impl.Agent.LandStoreReport

/-! The approved coherent-entry A. Report success is derived in the successful
snapshot branch; early refusal and retry branches need no report premise. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

theorem landWith_refusal_loaded {inp : Input} {json : Bool} {ws : String}
    {o l : Bytes} {st : FState} (hl : FState.load o l = .ok st)
    {dir ag it : String} {rd : List (List String)} {on : Option ChangeId}
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat}
    (hx : ExtraOkFlagged extra) (n : Nat)
    (hn : exitOf (landWith inp json ws o l dir ag it rd on st.nextChange extra) = some n)
    (hr : refusalCode n = true) :
    NoEffect (landWith inp json ws o l dir ag it rd on st.nextChange extra) := by
  let pr := p4Files o l inp.files on
  change NoEffect (landWithP inp json ws o l dir ag it rd on st.nextChange extra pr)
  change exitOf (landWithP inp json ws o l dir ag it rd on st.nextChange extra pr) = some n at hn
  by_cases hg : snapAppends ((landStore o l pr.1 dir ag it rd on st.nextChange).take 3) = true
  · obtain ⟨r, hrep⟩ := landStore_report hl pr.1 dir ag it rd on hg
    exact land_refusal_no_effect_of_report inp json ws o l dir ag it rd on st.nextChange pr hx
      (fun e he => by rw [hrep] at he; cases he) n hn hr
  · have hf : snapAppends ((landStore o l pr.1 dir ag it rd on st.nextChange).take 3) = false := by
      simpa using hg
    unfold landWithP
    simp only [hf, Bool.not_false, ↓reduceIte]
    refine noEffect_of_replyOnly ?_
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨noOut_replyOnly json (landStore_refusal_replyOnly o l pr.1 dir ag it rd on st.nextChange hf),
      failA_replyOnly _ _⟩

theorem landChecked_refusal_loaded {inp : Input} {json : Bool} {ws : String}
    {o l : Bytes} {st : FState} (hl : FState.load o l = .ok st)
    {dir ag it : String} {rd : List (List String)} {b : Base} {on : Option ChangeId}
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat}
    (hx : ExtraOkFlagged extra) (n : Nat)
    (hn : exitOf (landChecked inp json ws o l st dir ag it rd b on st.nextChange extra) = some n)
    (hr : refusalCode n = true) :
    NoEffect (landChecked inp json ws o l st dir ag it rd b on st.nextChange extra) := by
  have href := landWith_refusal_loaded (inp := inp) (json := json) (ws := ws)
    (dir := dir) (ag := ag) (it := it) (rd := rd) (on := on) hl hx n
  generalize he : landChecked inp json ws o l st dir ag it rd b on st.nextChange extra = acts at hn ⊢
  unfold landChecked at he
  dsimp only at he
  repeat' split at he
  all_goals subst acts
  all_goals first
    | exact noEffect_of_replyOnly (failA_replyOnly _ _)
    | exact href hn hr
    | (rw [exitOf_append, exitOf_modeStep] at hn
       have he := href hn hr
       have ho := appendedTo_of_noEffect he objFile
       have hlog := appendedTo_of_noEffect he logFile
       simp_all only [ho, hlog, List.isEmpty_nil, Bool.and_self, Bool.true_eq_false,
         not_true_eq_false])

/-- Whole land command, including early failures, retries, field/build extras,
and the mode step. The sole provenance premise is the approved load equation. -/
theorem land_refusal_no_effect (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (json : Bool) (inp : Input) (o l : Bytes) (st : FState)
    (hl : FState.load o l = .ok st) (n : Nat)
    (hx : exitOf (runAOn (.land ws ag it rd json) inp o l st) = some n)
    (hr : refusalCode n = true) :
    NoEffect (runAOn (.land ws ag it rd json) inp o l st) := by
  generalize he : runAOn (.land ws ag it rd json) inp o l st = acts at hx ⊢
  unfold runAOn at he
  dsimp only at he
  repeat' split at he
  all_goals subst acts
  all_goals first
    | exact noEffect_of_replyOnly (failA_replyOnly _ _)
    | exact retryActs_refusal_no_effect _ _ _ _ _ _ _ _ extraOkFlagged_base n hx hr
    | exact landChecked_refusal_loaded hl
        (extraOkFlagged_withBuildReads _ _
          (extraOkFlagged_withFields _ _ _ _ _ extraOkFlagged_base)) n hx hr

/-- A, approved by Kiran, 2026-12-16: exactly the previous statement with
load coherence added and the refusalUnproved exclusion removed. -/
theorem refusal_has_no_effect (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState)
    (hl : FState.load o l = .ok st) (hc : ACmd.refusalCommits cmd = false)
    (n : Nat) (hx : exitOf (runAOn cmd inp o l st) = some n) (hr : refusalCode n = true) :
    NoEffect (runAOn cmd inp o l st) := by
  cases cmd with
  | land ws ag it rd j => exact land_refusal_no_effect ws ag it rd j inp o l st hl n hx hr
  | _ => exact refusal_has_no_effect_of_unproved _ _ _ _ _ hc rfl n hx hr

#print axioms refusal_has_no_effect

#print axioms landWith_refusal_loaded
#print axioms landChecked_refusal_loaded
#print axioms land_refusal_no_effect
end Mochi.Impl.Agent
