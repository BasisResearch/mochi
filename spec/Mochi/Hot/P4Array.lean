import Mochi.Hot.P4Shared
import Mochi.Impl.Fast.LoadB

/-! Compare unchanged file lines as byte arrays; render list bytes only for a
file whose base and main differ. Line IDs, order and missing texts still count. -/
namespace Mochi.Impl.Agent.P4Array
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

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

def same (a b : Option (List (Nat × ByteArray))) : Bool :=
  match a, b with
  | none, none => true
  | some a, some b => sameLines a b
  | _, _ => false

theorem same_eq (a b : Option (List (Nat × ByteArray))) :
    same a b = (a.map (·.map BA.entL) == b.map (·.map BA.entL)) := by
  cases a <;> cases b <;> simp only [same, sameLines_eq, Option.map_none,
    Option.map_some] <;> rfl

@[noinline] def compareLines (st : FState) (on : Option ChangeId) (f g : Tree.Inode) :
    Bool × Thunk (Option P4Shared.Lines) × Thunk (Option P4Shared.Lines) :=
  let bv := P4Shared.baseView st on
  let leftA := Thunk.mk fun _ => bv.fileLinesA f
  let rightA := Thunk.mk fun _ => st.headView.fileLinesA g
  let left := Thunk.mk fun _ => leftA.get.map (·.map BA.entL)
  let right := Thunk.mk fun _ => rightA.get.map (·.map BA.entL)
  let eq := withPtrEq (bv.get (fileKey f)).asLines (st.headView.get (fileKey g)).asLines
    (fun _ => same leftA.get rightA.get)
    (fun he => by
      have h : bv.fileLines f = st.headView.fileLines g := by
        unfold FView.fileLines
        rw [he, P4Shared.sharedEnv st on, P4Shared.sharedTexts st on]
      change same (bv.fileLinesA f) (st.headView.fileLinesA g) = true
      rw [same_eq, ← fileLines_A, ← fileLines_A, h]
      exact beq_self_eq_true _)
  (eq, left, right)

theorem compareLines_eq (st : FState) (on : Option ChangeId) (f g : Tree.Inode) :
    compareLines st on f g = P4Shared.compareLines st on f g := by
  unfold compareLines P4Shared.compareLines
  simp only [withPtrEq, same_eq, Thunk.get, ← fileLines_A]

def step (st : FState) (on : Option ChangeId)
    (lb lm : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    (List String × ByteArray) × List (List String × String) :=
  if !Search.isLeanPath x.1 then (x, []) else
  match P4Shared.inode lb x.1, P4Shared.inode lm x.1 with
  | some f, some g =>
    let cmp := compareLines st on f g
    if cmp.1 then (x, []) else P4Shared.withLines cmp.2.1.get cmp.2.2.get x
  | _, _ => p4StepB (P4Shared.baseView st on) st.headView lb lm x

theorem step_eq (st : FState) (on : Option ChangeId)
    (lb lm : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    step st on lb lm x = P4Shared.step st on lb lm x := by
  simp only [step, P4Shared.step, compareLines_eq]
  rfl

def rebase (st : FState) (on : Option ChangeId) (W : WorkspaceB) :
    WorkspaceB × List (List String × String) :=
  let bv := P4Shared.baseView st on
  let lb := viewLive bv
  let lm := viewLive st.headView
  let rs := W.map (step st on lb lm)
  (rs.map (·.1), rs.flatMap (·.2))

theorem rebase_eq (st : FState) (on : Option ChangeId) (W : WorkspaceB) :
    rebase st on W = P4Shared.rebase st on W := by
  have he : step st on (viewLive (P4Shared.baseView st on)) (viewLive st.headView) =
      P4Shared.step st on (viewLive (P4Shared.baseView st on)) (viewLive st.headView) := by
    funext x
    exact step_eq st on _ _ x
  unfold rebase P4Shared.rebase
  dsimp only
  rw [he]

def run (st : FState) (W : WorkspaceB) (on : Option ChangeId) :
    WorkspaceB × List (List String × String) :=
  match on with
  | some b => if st.mainSet.contains b then rebase st on W else (W, [])
  | none => (W, [])

theorem run_eq (st : FState) (W : WorkspaceB) (on : Option ChangeId) :
    run st W on = P4Shared.run st W on := by
  cases on <;> simp only [run, P4Shared.run, rebase_eq]

@[csimp] theorem step_eq_array : @P4Shared.step = @step := by
  funext st on lb lm x
  exact (step_eq st on lb lm x).symm

@[csimp] theorem run_eq_array : @P4Shared.run = @run := by
  funext st W on
  exact (run_eq st W on).symm

#print axioms run_eq_array
#print axioms step_eq_array
end Mochi.Impl.Agent.P4Array
