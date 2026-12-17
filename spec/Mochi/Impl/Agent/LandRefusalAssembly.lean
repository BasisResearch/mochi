import Mochi.Impl.Agent.LandRefusal
import Mochi.Impl.Agent.FramesBridge

/-! Land's refusal composition. The report premise is explicit, as in
`land_refusal_no_effect_of_report`; it is not discharged for an arbitrary,
independently supplied `FState`. See `coord/C27-R-land-A.md`. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

theorem appendedTo_of_noEffect {acts : List Action} (h : NoEffect acts) (f : String) :
    appendedTo f acts = [] := by
  exact congrArg List.flatten (appends_nil_file h.1 f)

theorem landWith_refusal_no_effect_of_report (inp : Input) (json : Bool) (ws : String)
    (o l : Bytes) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (cid : ChangeId)
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat}
    (hx : ExtraOkFlagged extra)
    (hrep : ∀ e, reportData ((⟨o, l⟩ : Disk).performAll
        (landStore o l (p4Files o l inp.files on).1 dir ag it rd on cid)).objs
      ((⟨o, l⟩ : Disk).performAll
        (landStore o l (p4Files o l inp.files on).1 dir ag it rd on cid)).log cid ≠ .error e)
    (n : Nat) (hn : exitOf (landWith inp json ws o l dir ag it rd on cid extra) = some n)
    (hr : refusalCode n = true) :
    NoEffect (landWith inp json ws o l dir ag it rd on cid extra) :=
  land_refusal_no_effect_of_report inp json ws o l dir ag it rd on cid
    (p4Files o l inp.files on) hx hrep n hn hr

/-- A refusal with no appends bypasses the mode step too. -/
theorem landChecked_refusal_no_effect_of_report (inp : Input) (json : Bool) (ws : String)
    (o l : Bytes) (st : FState) (dir ag it : String) (rd : List (List String)) (b : Base)
    (on : Option ChangeId) (cid : ChangeId)
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat}
    (hx : ExtraOkFlagged extra)
    (hrep : ∀ e, reportData ((⟨o, l⟩ : Disk).performAll
        (landStore o l (p4Files o l inp.files on).1 dir ag it rd on cid)).objs
      ((⟨o, l⟩ : Disk).performAll
        (landStore o l (p4Files o l inp.files on).1 dir ag it rd on cid)).log cid ≠ .error e)
    (n : Nat)
    (hn : exitOf (landChecked inp json ws o l st dir ag it rd b on cid extra) = some n)
    (hr : refusalCode n = true) :
    NoEffect (landChecked inp json ws o l st dir ag it rd b on cid extra) := by
  have href := landWith_refusal_no_effect_of_report inp json ws o l dir ag it rd on cid
    hx hrep n
  generalize he : landChecked inp json ws o l st dir ag it rd b on cid extra = acts at hn ⊢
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
       have hl := appendedTo_of_noEffect he logFile
       simp_all only [ho, hl, List.isEmpty_nil, Bool.and_self, Bool.true_eq_false,
         not_true_eq_false])

/-- A retry either prints a refusal alone or has a successful/flagged report. -/
theorem retryActs_refusal_no_effect (inp : Input) (json : Bool) (ws dir : String)
    (o l : Bytes) (b : Base) (cid : ChangeId)
    {extra : FState → List (Change R) → Change R → Report →
      List Action × List (String × Forge.Json.J) × Nat}
    (hx : ExtraOkFlagged extra) (n : Nat)
    (hn : exitOf (retryActs inp json ws dir o l b cid extra) = some n)
    (hr : refusalCode n = true) :
    NoEffect (retryActs inp json ws dir o l b cid extra) := by
  unfold retryActs landReply at hn ⊢
  dsimp only at hn ⊢
  cases hrep : reportData (storePrefix o l cid).1 (storePrefix o l cid).2 cid with
  | error e =>
    apply noEffect_of_replyOnly
    simp only [List.all_append, Bool.and_eq_true]
    refine ⟨?_, failA_replyOnly _ _⟩
    cases json <;> cases b <;> simp [say, replyOnly]
  | ok x =>
    obtain ⟨s, c, r⟩ := x
    rw [hrep] at hn
    obtain ⟨k, hk, hok⟩ := landReplyOf_ok_exitOkFlagged inp json ws dir cid
      (retryDropped inp b cid (storePrefix o l cid).1 (storePrefix o l cid).2)
      true s c r hx
    rw [exitOf_append, hk] at hn
    cases hn
    rw [not_refusalCode_of_okFlagged hok] at hr
    cases hr

#print axioms landWith_refusal_no_effect_of_report
#print axioms landChecked_refusal_no_effect_of_report
#print axioms retryActs_refusal_no_effect
end Mochi.Impl.Agent
