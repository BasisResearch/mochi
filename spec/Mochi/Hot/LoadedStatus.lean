import Mochi.Foot.Reads
import Mochi.Hot.ViewFilesA

/-! Loaded-mode status keeps file bytes in arrays. The conflicted-base path
and all failures use the existing status operation unchanged. -/
namespace Mochi.Impl.Agent.LoadedStatus
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Remote Mochi.Foot

def diff (mine base : WorkspaceB) : List (List String) × List (List String) × List (List String) :=
  let mi := PathCache.firstMap mine
  let bi := PathCache.firstMap base
  ((mine.filter fun (p,b) => match bi[p]? with | some b' => !eqB b b' | none => false).map (·.1),
   (mine.filter fun (p,_) => (bi[p]?).isNone).map (·.1),
   (base.filter fun (p,_) => (mi[p]?).isNone).map (·.1))

theorem diff_eq (mine base : WorkspaceB) : diff mine base = wsDiff mine.toW base.toW := by
  rw [← wsDiffB_eq]
  simp only [diff, wsDiffB, PathCache.firstMap_get]
  rfl

def run (json : Bool) (ws : String) (inp : InputB) (st : FState) : List Action :=
  match Base.parse inp.base.toList with
  | some (.change n) =>
    if st.mainSet.contains n then
      match viewFilesBA (st.changeView n) with
      | some W => statusReport json ws n
          (diff (mkWorkspaceB (inp.files.filter fun (p,_) => !p.contains ".mochi")) W) []
      | none => statusActs json ws inp.toInput st
    else statusActs json ws inp.toInput st
  | _ => statusActs json ws inp.toInput st

theorem run_eq (json : Bool) (ws : String) (inp : InputB) (st : FState) :
    run json ws inp st = statusActs json ws inp.toInput st := by
  unfold run
  split
  · rename_i n hb
    split
    · rename_i hm
      split
      · rename_i W hw
        have hv : viewFiles (st.changeView n) = some W.toW := by
          rw [← viewFilesB_eq, ← viewFilesBA_eq, hw]
          rfl
        have hb' : Base.parse inp.toInput.base = some (.change n) := by
          simpa only [InputB.toInput, bl, ← BA.toList_eq] using hb
        have hf : WorkspaceB.toW (inp.files.filter fun (p,_) => !p.contains ".mochi") =
            inp.toInput.files.filter (fun (p,_) => !p.contains ".mochi") := by
          simp only [WorkspaceB.toW, InputB.toInput, bl, BA.toList_eq, List.filter_map, Function.comp_def]
        rw [diff_eq, mkWorkspaceB_toW]
        rw [hf]
        simp only [statusActs, hb', hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hv]
        rfl
      · rfl
    · rfl
  · rfl

#print axioms diff_eq
#print axioms run_eq
end Mochi.Impl.Agent.LoadedStatus
