import Mochi.Hot.ViewFilesA
import Mochi.Impl.Agent.LandU

/-!
# The byte-array side of landing on a conflicted base

The daemon's landing reads the workspace as byte arrays (C31-G5), so what the
landing leaves alone and how a prior landing is recognised both need a
byte-array form:

* `leftAloneB`: `leftAlone` comparing the workspace's bytes with the side
  through `eqLinesB`, which converts neither (`leftAloneB_eq`).
* `viewFilesAnyBA`: `viewFilesAny` on the view's byte-array lines
  (`viewFilesAnyBA_eq`), and `priorLandingWBU` through it
  (`priorLandingWBU_eq`) -- the daemon's recognition of a prior landing on a
  base that still carries a conflict, which `viewFilesB` cannot see.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- `leftAlone` over a `ByteArray` workspace. -/
def leftAloneB (st : FState) (W : WorkspaceB) (on : Option ChangeId) : List (Tree.Inode × ChangeId) :=
  match on with
  | none => []
  | some n =>
    let v := st.changeView n
    let tops := (v.get treePath).treeOps.toList
    let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
    let tc := treeConflicts tops
    fs.filterMap fun (f, p) =>
      if (v.fileLinesA f).isSome || tc.contains f then none else
      match sideFirst st f, W.lookup p with
      | some (i, ls), some bytes => if eqLinesB (ls.map (·.2)) bytes then some (f, i) else none
      | _, _ => none

theorem leftAloneB_eq (st : FState) (W : WorkspaceB) (on : Option ChangeId) :
    leftAloneB st W on = leftAlone st W.toW on := by
  unfold leftAloneB leftAlone
  cases on with
  | none => rfl
  | some n =>
    dsimp only
    congr 1
    funext x
    obtain ⟨f, p⟩ := x
    rw [fileLines_A, Option.isSome_map, lookup_toW]
    cases h : ((st.changeView n).fileLinesA f).isSome ||
        (treeConflicts ((st.changeView n).get treePath).treeOps.toList).contains f with
    | true => simp only [h, ↓reduceIte]
    | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte]
      cases sideFirst st f with
      | none => rfl
      | some y =>
        cases hw : W.lookup p with
        | none => rfl
        | some bytes =>
          simp only [Option.map_some]
          rw [eqLinesB_eq]
          simp

/-- A base with no conflict has nothing to leave alone. -/
theorem leftAloneB_nil (st : FState) (W : WorkspaceB) (on : Option ChangeId)
    (h : undecided st on [] = []) : leftAloneB st W on = [] := by
  rw [leftAloneB_eq]
  exact leftAlone_nil st W.toW on h

/-- `leftAloneB`, computed only when the base carries a conflict: where
`undecided` is empty there is nothing to leave alone (`leftAloneB_nil`), so an
ordinary landing does not walk the live files again. -/
def leftAloneIf (st : FState) (W : WorkspaceB) (on : Option ChangeId) (us : List (Nat × List String)) :
    List (Tree.Inode × ChangeId) :=
  if us.isEmpty then [] else leftAloneB st W on

theorem leftAloneIf_eq (st : FState) (W : WorkspaceB) (on : Option ChangeId)
    {us : List (Nat × List String)} (h : us = undecided st on []) :
    leftAloneIf st W on us = leftAloneB st W on := by
  unfold leftAloneIf
  split
  · next he => exact (leftAloneB_nil st W on (h ▸ List.isEmpty_iff.1 he)).symm
  · rfl

/-- `viewFilesAny` on the view's byte-array lines. -/
def viewFilesAnyBA (st : FState) (v : FView) : WorkspaceB :=
  let tops := (v.get treePath).treeOps.toList
  let fs := (liveFiles tops (lenientTree tops)).filter fun (_, p) => !p.contains ".mochi"
  mkWorkspaceB (fs.map fun (x : Tree.Inode × List String) => match v.fileLinesA x.1 with
    | some ls => (x.2, joinBA (ls.map (·.2)))
    | none => (x.2, (((sides st x.1).head?.map (·.2)).getD []).toByteArray))

theorem viewFilesAnyBA_eq (st : FState) (v : FView) :
    (viewFilesAnyBA st v).toW = viewFilesAny st v := by
  unfold viewFilesAnyBA viewFilesAny
  rw [mkWorkspaceB_toW]
  congr 1
  simp only [WorkspaceB.toW, List.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply, fileLines_A]
  cases h : v.fileLinesA x.1 with
  | none =>
    simp only [Option.map_none]
    rw [BA.toList_toByteArray]
  | some ls =>
    simp only [Option.map_some, List.map_map]
    rw [joinBA_toList]
    simp [BA.entL, Function.comp_def]

/-- `priorLandingWB` through `viewFilesAnyBA`: a landing that leaves a
conflicted file alone leaves `main` conflicted, which `viewFilesB` reads as no
workspace at all. -/
def priorLandingWBU (st : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files : WorkspaceB) : Option ChangeId :=
  let W := mkWorkspaceB files
  st.main.toList.find? fun i => match st.changes[i]? with
    | some c => c.info.agent == ag && c.info.intent == it && c.deps == baseDeps b &&
        (let F := viewFilesAnyBA st (st.changeView i)
         eqWB F W || (p4ShapeB F W && p4LandedOnB st (pre i) i b files))
    | none => false

/-- **The daemon's recognition is the client's.** -/
theorem priorLandingWBU_eq (st : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files : WorkspaceB) :
    priorLandingWBU st pre ag it b files = priorLandingWU st pre ag it b files.toW := by
  unfold priorLandingWBU priorLandingWU
  dsimp only
  congr 1; funext i
  cases st.changes[i]? with
  | none => rfl
  | some c =>
    dsimp only
    congr 1
    rw [← viewFilesAnyBA_eq st (st.changeView i), ← mkWorkspaceB_toW]
    simp only [eqWB_eq, p4ShapeB_eq, p4LandedOnB_eq]

end Mochi.Impl.Agent
