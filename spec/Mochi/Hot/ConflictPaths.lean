import Mochi.Hot.ItemsC

/-!
Share the head's live files between the two conflict lists, and share the
historical location index between tree-conflict names. Historical paths must
retain removed inodes and the last move; the live-file list cannot replace
them. All equalities below hold without a clean-tree or uniqueness premise.
-/
namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Forge

/-- Update the display-only last location, including moves and ignoring removals. -/
def lastLocStep (m : Std.HashMap Tree.Inode Tree.Loc) (o : Tree.Op) :
    Std.HashMap Tree.Inode Tree.Loc :=
  match o.raw with
  | .mk p n _ => m.insert o.id (p, n)
  | .mv f p n => m.insert f (p, n)
  | .chmod f p n _ => m.insert f (p, n)
  | .rm _ => m

/-- One historical location scan for all names in a report. -/
def lastLocMap (ops : List Tree.Op) : Std.HashMap Tree.Inode Tree.Loc :=
  ops.foldl lastLocStep ∅

theorem lastLocStep_get (m : Std.HashMap Tree.Inode Tree.Loc) (o : Tree.Op) (f : Tree.Inode) :
    (lastLocStep m o)[f]? = (match o.raw with
      | .mk p n _ => if o.id == f then some (p, n) else m[f]?
      | .mv g p n => if g == f then some (p, n) else m[f]?
      | .chmod g p n _ => if g == f then some (p, n) else m[f]?
      | .rm _ => m[f]?) := by
  cases ho : o.raw <;> simp only [lastLocStep, ho, Std.HashMap.getElem?_insert]
  all_goals simp only [beq_iff_eq]; split <;> rename_i h <;> simp_all

theorem lastLoc_fold_get (ops : List Tree.Op) (m : Std.HashMap Tree.Inode Tree.Loc) (f : Tree.Inode) :
    (ops.foldl lastLocStep m)[f]? = ops.foldl (fun acc o => match o.raw with
      | .mk p n _ => if o.id == f then some (p, n) else acc
      | .mv g p n => if g == f then some (p, n) else acc
      | .chmod g p n _ => if g == f then some (p, n) else acc
      | .rm _ => acc) m[f]? := by
  induction ops generalizing m with
  | nil => rfl
  | cons o ops ih =>
    simp only [List.foldl_cons, ih, lastLocStep_get]

theorem lastLocMap_get (ops : List Tree.Op) (f : Tree.Inode) :
    (lastLocMap ops)[f]? = lastLoc ops f := by
  unfold lastLocMap
  rw [lastLoc_fold_get]
  simp only [Std.HashMap.getElem?_empty, lastLoc]
  congr 1

/-- The original fuel bound and last-location semantics, with indexed parents. -/
def lastPathM (m : Std.HashMap Tree.Inode Tree.Loc) : Nat → Tree.Inode → Option (List String)
  | 0, _ => none
  | k + 1, f => do
    let (p, n) ← m[f]?
    match p with
    | .root => pure [n]
    | .inode d => (lastPathM m k d).map (· ++ [n])

theorem lastPathM_eq (ops : List Tree.Op) :
    ∀ k f, lastPathM (lastLocMap ops) k f = lastPath ops k f
  | 0, _ => rfl
  | k + 1, f => by
    simp only [lastPathM, lastPath, lastLocMap_get]
    cases lastLoc ops f with
    | none => rfl
    | some loc =>
      rcases loc with ⟨p, n⟩
      cases p <;> simp only [lastPathM_eq ops k] <;> rfl

theorem lastPathOfM_eq (src : Repo.Src) :
    lastPathM (lastLocMap src.tree) (src.tree.length + 1) = lastPathOf src := by
  funext f
  exact lastPathM_eq src.tree (src.tree.length + 1) f

theorem conflictFilesH_files (st : FState) :
    conflictFilesV (Repo.files (LogF.srcH st)) (BlameF.conflictsF st) = conflictFilesH st := rfl

theorem conflictFilesLenientH_files (st : FState) :
    conflictFilesLenientV (Repo.files (LogF.srcH st)) (LogF.srcH st).tree
      (BlameF.conflictsF st) = conflictFilesLenientH st := rfl

/-- `conflictsF` also consults the live files; share that same result. -/
def conflictsHFiles (st : FState) (fo : Option (List (Nat × List String))) : List Nat :=
  let src := LogF.srcH st
  match fo with
  | some fs =>
    let live := Std.HashSet.ofList (fs.map (·.1))
    BlameF.rangeFilter (fun f => live.contains f && (src.doc f).isNone) (BlameF.nidC st) []
  | none => BlameF.rangeFilter (fun f => (src.doc f).isNone) (BlameF.nidC st) []

theorem conflictsHFiles_eq (st : FState) :
    conflictsHFiles st (Repo.files (LogF.srcH st)) = BlameF.conflictsF st := rfl

/-- Use one historical location index for every tree-conflict name. -/
def treeConflictPaths (src : Repo.Src) : List (List String) :=
  match (treeConflicts src.tree).eraseDups with
  | [] => []
  | fs@(_ :: _) =>
    let locs := lastLocMap src.tree
    fs.filterMap (lastPathM locs (src.tree.length + 1))

theorem treeConflictPaths_eq (src : Repo.Src) :
    treeConflictPaths src = (treeConflicts src.tree).eraseDups.filterMap (lastPathOf src) := by
  unfold treeConflictPaths
  cases (treeConflicts src.tree).eraseDups with
  | nil => rfl
  | cons f fs => simp only [lastPathOfM_eq]

/-- One `Repo.files` result and one conflicted-inode list for the whole report. -/
def headConflictPaths (st : FState) : List (List String) :=
  let src := LogF.srcH st
  let fo := Repo.files src
  let cs := conflictsHFiles st fo
  (conflictFilesV fo cs ++ conflictFilesLenientV fo src.tree cs).map (·.2) ++ treeConflictPaths src

theorem headConflictPaths_eq (st : FState) :
    headConflictPaths st = (conflictFilesH st ++ conflictFilesLenientH st).map (·.2) ++
      (treeConflicts (LogF.srcH st).tree).eraseDups.filterMap (lastPathOf (LogF.srcH st)) := by
  simp only [headConflictPaths, conflictsHFiles_eq, conflictFilesH_files,
    conflictFilesLenientH_files, treeConflictPaths_eq]

end Mochi.Impl.Agent
