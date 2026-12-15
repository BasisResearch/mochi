import Mochi.Foot.P4BytesRead
import Mochi.Foot.FlatAdvance

namespace Mochi.Foot.P4TabRead
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def lines (tab : Option TabI) (R : Rd) (on : Option ChangeId)
    (lf : Option (List (Tree.Inode × List String))) (p : List String) :
    Option (List (Nat × ByteArray)) :=
  lf.bind fun fs => (fs.find? (·.2 == p)).bind fun (f, _) => fileLinesTab tab R on f

theorem lines_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (on lf p) :
    lines tab R on lf p = P4BytesRead.lines R (baseGetRd R on) lf p := by
  simp only [lines,P4BytesRead.lines,fileLinesTab_eq tab I hR ht]

def step (tab : Option TabI) (R : Rd) (on : Option ChangeId)
    (lb lm : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    (List String × ByteArray) × List (List String × String) :=
  if !Search.isLeanPath x.1 then (x, []) else
  match lines tab R on lb x.1, lines tab R none lm x.1 with
  | some left, some right =>
    if P4BytesRead.sameLines left right then (x, []) else
    let lb := left.map BA.entL
    let lm := right.map BA.entL
    let bytes := x.2.toList
    let lw := (List.range (splitLines bytes).length).zip (splitLines bytes) |>.map fun (i, b) => (i + 1, b)
    let cs := contested lb lm lw x.1
    if cs.isEmpty then (x, []) else
    ((x.1, (joinLines (replaceDecls lw cs)).toByteArray), cs.map fun tc => (x.1, nameStr tc.1.name))
  | _, _ => (x, [])

theorem step_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (on lb lm x) :
    step tab R on lb lm x = P4BytesRead.step R (baseGetRd R on) R.head lb lm x := by
  simp only [step,P4BytesRead.step,lines_eq tab I hR ht,baseGetRd]
  rfl

def on (tab : Option TabI) (R : Rd) (files : WorkspaceB) (base : Option ChangeId) :
    WorkspaceB × List (List String × String) :=
  match base with
  | none => (files, [])
  | some i =>
    if R.main.contains i then
      let b := baseGetRd R (some i)
      let r := files.map (step tab R (some i) (viewLiveRd b) (viewLiveRd R.head))
      (r.map (·.1), r.flatMap (·.2))
    else (files, [])

theorem on_eq (tab : Option TabI) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (ht : TabIFor st tab) (files base) :
    on tab R files base = p4OnRd R files base := by
  rw [← P4BytesRead.on_eq]
  cases base with
  | none => rfl
  | some i =>
    simp only [on,P4BytesRead.on]
    split
    · next hm =>
      have hb : baseGetRd R (some i) = R.snap i := by
        funext p
        simp only [baseGetRd,landSnapRd,hm,ite_true]
      have he : step tab R (some i) (viewLiveRd (R.snap i)) (viewLiveRd R.head) =
          P4BytesRead.step R (R.snap i) R.head (viewLiveRd (R.snap i)) (viewLiveRd R.head) := by
        funext x
        rw [step_eq tab I hR ht,hb]
      simp only [P4BytesRead.rebase,hb,he]
    · rfl

#print axioms lines_eq
#print axioms step_eq
#print axioms on_eq
end Mochi.Foot.P4TabRead
