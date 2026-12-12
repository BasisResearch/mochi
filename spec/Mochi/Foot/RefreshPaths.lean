import Mochi.Foot.RefreshRead

namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def pathIndex (v : ReplyRd.View) : Option (List (Tree.Inode × List String)) :=
  (TreeK.flatten ⟨v.tree⟩).map (liveFiles v.tree)

def indexedFile (v : ReplyRd.View) (ix : Option (List (Tree.Inode × List String)))
    (p : List String) : Option (List Bytes) :=
  match ix with
  | none => none
  | some fs => match fs.find? (·.2 == p) with
    | none => none
    | some (f, _) => (v.lines f).map (·.map (·.2))

theorem indexedFile_eq (v : ReplyRd.View) (p : List String) :
    indexedFile v (pathIndex v) p = ReplyRd.fileAt v p := by
  unfold indexedFile pathIndex ReplyRd.fileAt
  cases TreeK.flatten ⟨v.tree⟩ <;> rfl

/-- Keep each tree's flattened path list once; only the two requested files'
lines are read while comparing a path. -/
def changedIndexed (u v : ReplyRd.View) : List (List String) :=
  let ui := pathIndex u
  let vi := pathIndex v
  let ps := fun ix => ((ix.getD []).filter fun (_, p) => !p.contains ".mochi").map (·.2)
  ((ps ui ++ ps vi).eraseDups).filter fun p => indexedFile u ui p != indexedFile v vi p

theorem indexedPaths_eq (v : ReplyRd.View) :
    (((pathIndex v).getD []).filter fun (_, p) => !p.contains ".mochi").map (·.2) = paths v := by
  unfold pathIndex paths
  cases TreeK.flatten ⟨v.tree⟩ <;> rfl

theorem changedIndexed_eq (u v : ReplyRd.View) : changedIndexed u v = changedPaths u v := by
  simp only [changedIndexed, indexedPaths_eq, indexedFile_eq, changedPaths]

end Mochi.Foot.RefreshRd
