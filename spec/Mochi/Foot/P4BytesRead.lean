import Mochi.Foot.LandRead

/-! Keep mapped P4's equal-file comparison in byte arrays. The reference
converts both files to byte lists even when no declaration merge is needed.
These equalities hold for arbitrary readers, paths and missing texts. -/
namespace Mochi.Foot.P4BytesRead
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def sameLines : List (Nat × ByteArray) → List (Nat × ByteArray) → Bool
  | [], [] => true
  | a :: as, b :: bs => (a.1 == b.1 && eqB a.2 b.2) && sameLines as bs
  | _, _ => false

theorem sameLines_eq (as bs : List (Nat × ByteArray)) :
    sameLines as bs = (as.map BA.entL == bs.map BA.entL) := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      apply Bool.eq_iff_iff.2
      simp only [sameLines, ih, Bool.and_eq_true, eqB_iff, beq_iff_eq,
        List.map_cons, List.cons.injEq, BA.entL, Prod.mk.injEq]

def lines (R : Rd) (get : Path → FRC) (lf : Option (List (Tree.Inode × List String)))
    (p : List String) : Option (List (Nat × ByteArray)) :=
  lf.bind fun fs => (fs.find? (·.2 == p)).bind fun (f, _) =>
    fileLinesARd R (get (fileKey f))

theorem lines_eq (R : Rd) (get : Path → FRC) (lf : Option (List (Tree.Inode × List String)))
    (p : List String) :
    (lines R get lf p).map (·.map BA.entL) = linesAtLRd R get lf p := by
  simp only [lines, linesAtLRd, Option.map_bind, Function.comp_def]

def step (R : Rd) (base main : Path → FRC)
    (lb0 lm0 : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    (List String × ByteArray) × List (List String × String) :=
  if !Search.isLeanPath x.1 then (x, []) else
  match lines R base lb0 x.1, lines R main lm0 x.1 with
  | some left, some right =>
    if sameLines left right then (x, []) else
    let lb := left.map BA.entL
    let lm := right.map BA.entL
    let bytes := x.2.toList
    let lw := (List.range (splitLines bytes).length).zip (splitLines bytes) |>.map fun (i, b) => (i + 1, b)
    let cs := contested lb lm lw x.1
    if cs.isEmpty then (x, []) else
    ((x.1, (joinLines (replaceDecls lw cs)).toByteArray), cs.map fun tc => (x.1, nameStr tc.1.name))
  | _, _ => (x, [])

theorem step_eq (R : Rd) (base main : Path → FRC)
    (lb lm : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    step R base main lb lm x = p4StepRd R base main lb lm x := by
  unfold step p4StepRd
  dsimp only
  simp only [← lines_eq]
  cases lines R base lb x.1 <;> cases lines R main lm x.1 <;>
    simp only [Option.map_none, Option.map_some, sameLines_eq]

def rebase (R : Rd) (base main : Path → FRC) (W : WorkspaceB) :
    WorkspaceB × List (List String × String) :=
  let r := W.map (step R base main (viewLiveRd base) (viewLiveRd main))
  (r.map (·.1), r.flatMap (·.2))

theorem rebase_eq (R : Rd) (base main : Path → FRC) (W : WorkspaceB) :
    rebase R base main W = p4RebaseRd R base main W := by
  have he : step R base main (viewLiveRd base) (viewLiveRd main) =
      p4StepRd R base main (viewLiveRd base) (viewLiveRd main) :=
    funext (step_eq R base main (viewLiveRd base) (viewLiveRd main))
  simp only [rebase, p4RebaseRd, he]

def on (R : Rd) (files : WorkspaceB) (base : Option ChangeId) :
    WorkspaceB × List (List String × String) :=
  match base with
  | some i => if R.main.contains i then rebase R (R.snap i) R.head files else (files, [])
  | none => (files, [])

theorem on_eq (R : Rd) (files : WorkspaceB) (base : Option ChangeId) :
    on R files base = p4OnRd R files base := by
  cases base <;> simp only [on, p4OnRd, rebase_eq]

theorem p4OnRd_eq_bytes : @p4OnRd = @on := by
  funext R files base
  exact (on_eq R files base).symm

#print axioms sameLines_eq
#print axioms lines_eq
#print axioms step_eq
#print axioms rebase_eq
#print axioms on_eq
#print axioms p4OnRd_eq_bytes
end Mochi.Foot.P4BytesRead
