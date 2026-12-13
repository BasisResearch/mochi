import Mochi.Hot.LandB

namespace Mochi.Impl.Agent.P4Shared
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

def baseView (st : FState) (on : Option ChangeId) : FView :=
  match on with | some n => st.changeView n | none => st.headView

theorem sharedEnv (st : FState) (on : Option ChangeId) :
    (baseView st on).env = st.headView.env := by cases on <;> rfl

theorem sharedTexts (st : FState) (on : Option ChangeId) :
    (baseView st on).texts = st.headView.texts := by cases on <;> rfl

abbrev Lines := List (Nat × Bytes)

/-- Keep fallback renderings in thunks so a changed graph is rendered once. -/
@[noinline] def compareLines (st : FState) (on : Option ChangeId) (f g : Tree.Inode) :
    Bool × Thunk (Option Lines) × Thunk (Option Lines) :=
  let bv := baseView st on
  let left := Thunk.mk fun _ => bv.fileLines f
  let right := Thunk.mk fun _ => st.headView.fileLines g
  let same := withPtrEq (bv.get (fileKey f)).asLines (st.headView.get (fileKey g)).asLines
    (fun _ => left.get == right.get)
    (fun he => by
      have h : bv.fileLines f = st.headView.fileLines g := by
        unfold FView.fileLines
        rw [he, sharedEnv st on, sharedTexts st on]
      change (bv.fileLines f == st.headView.fileLines g) = true
      rw [h]
      exact beq_self_eq_true _)
  (same, left, right)

theorem compared_fst (st : FState) (on : Option ChangeId) (f g : Tree.Inode) :
    (compareLines st on f g).1 = ((baseView st on).fileLines f == st.headView.fileLines g) := rfl

theorem compared_left (st : FState) (on : Option ChangeId) (f g : Tree.Inode) :
    (compareLines st on f g).2.1.get = (baseView st on).fileLines f := rfl

theorem compared_right (st : FState) (on : Option ChangeId) (f g : Tree.Inode) :
    (compareLines st on f g).2.2.get = st.headView.fileLines g := rfl

def inode (L : Option (List (Tree.Inode × List String))) (p : List String) : Option Tree.Inode :=
  L.bind fun xs => (xs.find? (·.2 == p)).map Prod.fst

theorem linesAt_inode (v : FView) (L : Option (List (Tree.Inode × List String))) (p : List String) :
    linesAtL v L p = (inode L p).bind v.fileLines := by
  unfold linesAtL inode
  cases L with
  | none => rfl
  | some xs =>
    dsimp only
    cases hf : xs.find? (·.2 == p) <;> simp only [Option.bind_some, hf, Option.bind_none, Option.map_none, Option.map_some]

def withLines (lb lm : Option Lines) (x : List String × ByteArray) :
    (List String × ByteArray) × List (List String × String) :=
  let p := x.1
  if !Search.isLeanPath p then (x, []) else
  match lb, lm with
  | some lb, some lm =>
    if lb == lm then (x, []) else
    let bytes := x.2.toList
    let lw := (List.range (splitLines bytes).length).zip (splitLines bytes) |>.map fun (i, b) => (i + 1, b)
    let cs := contested lb lm lw p
    if cs.isEmpty then (x, []) else
    ((p, (joinLines (replaceDecls lw cs)).toByteArray), cs.map fun tc => (p, nameStr tc.1.name))
  | _, _ => (x, [])

def step (st : FState) (on : Option ChangeId)
    (lb lm : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    (List String × ByteArray) × List (List String × String) :=
  if !Search.isLeanPath x.1 then (x, []) else
  match inode lb x.1, inode lm x.1 with
  | some f, some g =>
    let cmp := compareLines st on f g
    if cmp.1 then (x, []) else withLines cmp.2.1.get cmp.2.2.get x
  | _, _ => p4StepB (baseView st on) st.headView lb lm x

theorem step_eq (st : FState) (on : Option ChangeId)
    (lb lm : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    step st on lb lm x = p4StepB (baseView st on) st.headView lb lm x := by
  unfold step
  split
  · next h => simp [p4StepB, h]
  · next hl =>
    cases hb : inode lb x.1 <;> cases hm : inode lm x.1 <;> dsimp only <;> try rfl
    rename_i f g
    simp only [compared_fst, compared_left, compared_right]
    unfold withLines p4StepB
    simp only [hl, Bool.false_eq_true, ↓reduceIte, linesAt_inode, hb, hm, Option.bind_some]
    cases (baseView st on).fileLines f <;> cases st.headView.fileLines g <;> simp
    intro he hn
    exact False.elim (hn he)

def rebase (st : FState) (on : Option ChangeId) (W : WorkspaceB) : WorkspaceB × List (List String × String) :=
  let bv := baseView st on
  let lb := viewLive bv
  let lm := viewLive st.headView
  let rs := W.map (step st on lb lm)
  (rs.map (·.1), rs.flatMap (·.2))

theorem rebase_eq (st : FState) (on : Option ChangeId) (W : WorkspaceB) :
    rebase st on W = p4RebaseB (baseView st on) st.headView W := by
  have he : step st on (viewLive (baseView st on)) (viewLive st.headView) =
      p4StepB (baseView st on) st.headView (viewLive (baseView st on)) (viewLive st.headView) := by
    funext x
    exact step_eq st on _ _ x
  unfold rebase p4RebaseB
  dsimp only
  rw [he]

def run (st : FState) (W : WorkspaceB) (on : Option ChangeId) : WorkspaceB × List (List String × String) :=
  match on with
  | some b => if st.mainSet.contains b then rebase st on W else (W, [])
  | none => (W, [])

theorem run_eq (st : FState) (W : WorkspaceB) (on : Option ChangeId) :
    run st W on = p4OnB st W on := by
  cases on <;> simp only [run, p4OnB, rebase_eq, baseView]

@[csimp] theorem p4OnB_eq_shared : @p4OnB = @run := by
  funext st W on
  exact (run_eq st W on).symm

#print axioms run_eq
end Mochi.Impl.Agent.P4Shared
