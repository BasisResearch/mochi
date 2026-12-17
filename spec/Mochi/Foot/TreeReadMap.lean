import Mochi.Foot.TreePastCut
import Mochi.Foot.ReplyTabPlan

namespace Mochi.Foot.TreeReadMap
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Forge.HeadTree

def get (g : Tree.Op → Tree.Op) (read : Path → FRC) : Path → FRC
  | [] => TreePastCut.frc g (read [])
  | p@(_::_) => read p

def reader (g : Tree.Op → Tree.Op) (R : Rd) : Rd :=
  {R with head := get g R.head, snap := fun i => get g (R.snap i)}

def Valid (g : Tree.Op → Tree.Op) (R : Rd) : Prop :=
  Keeps (R.head treePath).treeOps.toList g ∧ ∀ i, Keeps (R.snap i treePath).treeOps.toList g

theorem baseGet (g : Tree.Op → Tree.Op) (R : Rd) (on : Option ChangeId) :
    baseGetRd (reader g R) on = get g (baseGetRd R on) := by
  cases on with
  | none => rfl
  | some i =>
    funext p
    by_cases hm : i ∈ R.main
    all_goals cases p <;> simp [baseGetRd,landSnapRd,reader,get,hm,TreePastCut.frc_empty]

theorem get_treeOps (g : Tree.Op → Tree.Op) (read : Path → FRC) :
    (get g read treePath).treeOps.toList = (read treePath).treeOps.toList.map g := by
  simp only [get,treePath,TreePastCut.frc_treeOps,Array.toList_map]

theorem get_fileKey (g : Tree.Op → Tree.Op) (read : Path → FRC) (f : Nat) :
    get g read (fileKey f) = read (fileKey f) := rfl

theorem fileLines (g : Tree.Op → Tree.Op) (R : Rd) (x : FRC) :
    fileLinesARd (reader g R) x = fileLinesARd R x := rfl

theorem fileLines_map (g : Tree.Op → Tree.Op) (R : Rd) (x : FRC) :
    fileLinesARd (reader g R) (TreePastCut.frc g x) = fileLinesARd R x := by
  simp only [fileLinesARd,TreePastCut.frc_asLines,reader]

theorem viewLive (g : Tree.Op → Tree.Op) (read : Path → FRC)
    (K : Keeps (read treePath).treeOps.toList g) :
    viewLiveRd (get g read) = viewLiveRd read := by
  have hl : liveFiles ((read treePath).treeOps.toList.map g) = liveFiles (read treePath).treeOps.toList :=
    funext (liveFiles_map K.id K.raw (read treePath).treeOps.toList)
  simp only [viewLiveRd,get_treeOps,flatten_map K,hl]

theorem headPaths (g : Tree.Op → Tree.Op) (read : Path → FRC)
    (K : Keeps (read treePath).treeOps.toList g) :
    headPathsRd (get g read) = headPathsRd read := by
  simp only [headPathsRd,get_treeOps,flatten_map K,liveFiles_map K.id K.raw]

theorem viewFiles (g : Tree.Op → Tree.Op) (R : Rd) (read : Path → FRC)
    (K : Keeps (read treePath).treeOps.toList g) :
    viewFilesRd (reader g R) (get g read) = viewFilesRd R read := by
  simp only [viewFilesRd,get_treeOps,flatten_map K,liveFiles_map K.id K.raw,get_fileKey,fileLines]

theorem linesAt (g : Tree.Op → Tree.Op) (R : Rd) (read : Path → FRC)
    (lf : Option (List (Tree.Inode × List String))) (p : List String) :
    linesAtLRd (reader g R) (get g read) lf p = linesAtLRd R read lf p := by
  simp only [linesAtLRd,get_fileKey,fileLines]

theorem readCache_map (g : Tree.Op → Tree.Op) (R : Rd) (read : Path → FRC)
    (K : Keeps (read treePath).treeOps.toList g) :
    readCache (reader g R) (get g read) = readCache R read := by
  simp only [readCache,viewLive g read K,get_fileKey,fileLines]

theorem typedPaths (g : Tree.Op → Tree.Op) (R : Rd) (read : Path → FRC)
    (K : Keeps (read treePath).treeOps.toList g) (files : WorkspaceB) :
    typedPathsRd (reader g R) (get g read) files = typedPathsRd R read files := by
  simp only [typedPathsRd,viewFiles g R read K]

theorem typedCovered (g : Tree.Op → Tree.Op) (R : Rd) (read : Path → FRC)
    (K : Keeps (read treePath).treeOps.toList g) (files : WorkspaceB) :
    typedPathsCoveredRd (reader g R) (get g read) files = typedPathsCoveredRd R read files := by
  simp only [typedPathsCoveredRd,headPaths g read K,typedPaths g R read K]

theorem base_keeps {g : Tree.Op → Tree.Op} {R : Rd} (V : Valid g R) (on : Option ChangeId) :
    Keeps (baseGetRd R on treePath).treeOps.toList g := by
  cases on with
  | none => exact V.1
  | some i =>
    simp only [baseGetRd,landSnapRd]
    split
    · exact V.2 i
    · exact ⟨V.1.id,V.1.raw,by intros a ha; cases ha⟩

theorem fileLinesTab_map (g : Tree.Op → Tree.Op) (R : Rd) (tab : Option TabI) (on : Option ChangeId) (f : Nat) :
    fileLinesTab tab (reader g R) on f = fileLinesTab tab R on f := by
  have hm (c) : flatBaseMatches (reader g R) on c = flatBaseMatches R on c := by cases on <;> rfl
  simp only [fileLinesTab,baseGet,get_fileKey,fileLines,hm]
  rfl

#print axioms viewFiles
#print axioms typedCovered
#print axioms fileLinesTab_map
end Mochi.Foot.TreeReadMap
