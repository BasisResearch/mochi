import Mochi.Hot.LandB
import Mochi.Impl.BCodec

/-!
# C27-S4: a view's files as byte arrays without list bytes

`viewFilesB` (the landing check's and the retry check's render of a change's
view) builds each file through `List UInt8` lines (`fileLines`, `joinLines`).
`viewFilesBA` joins the view's byte-array lines directly (`fileLinesA`,
`joinBA`); `viewFilesBA_eq`: the same files. `priorLandingWBA` is
`priorLandingWB` on it (`@[csimp] priorLandingWB_eq_A`).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

def joinGo (acc : ByteArray) : List ByteArray → ByteArray
  | [] => acc
  | a :: l => joinGo ((acc.push nl) ++ a) l

/-- `joinLines` on byte arrays. -/
def joinBA : List ByteArray → ByteArray
  | [] => .empty
  | a :: l => joinGo a l

theorem joinGo_toList : ∀ (l : List ByteArray) (acc : ByteArray),
    (joinGo acc l).toList = acc.toList ++ l.flatMap (fun a => nl :: a.toList)
  | [], acc => by simp [joinGo]
  | a :: l, acc => by
    rw [joinGo, joinGo_toList l, BA.toList_append, BA.toList_push]
    simp

theorem intercalate_cons (a : Bytes) : ∀ (l : List Bytes),
    [nl].intercalate (a :: l) = a ++ l.flatMap (fun b => nl :: b)
  | [] => by simp
  | b :: l => by
    rw [List.intercalate_cons_cons, intercalate_cons b l]
    simp

theorem joinBA_toList (ls : List ByteArray) : (joinBA ls).toList = joinLines (ls.map (·.toList)) := by
  unfold joinLines
  cases ls with
  | nil => simp [joinBA]
  | cons a l =>
    simp only [joinBA, joinGo_toList, List.map_cons]
    rw [intercalate_cons]
    simp [List.flatMap_map]

theorem joinBA_eq (ls : List ByteArray) : (joinLines (ls.map (·.toList))).toByteArray = joinBA ls := by
  rw [← joinBA_toList]; exact BA.toByteArray_toList _

/-- `viewFilesB` on the view's byte-array lines. -/
def viewFilesBA (v : FView) : Option WorkspaceB :=
  let tops := (v.get treePath).treeOps.toList
  match TreeK.flatten ⟨tops⟩ with
  | none => none
  | some t =>
    let fs := (liveFiles tops t).filter fun (_, p) => !p.contains ".mochi"
    (fs.mapM fun (x : Tree.Inode × List String) =>
      (v.fileLinesA x.1).map fun (ls : List (Nat × ByteArray)) => (x.2, joinBA (ls.map (·.2)))).map
        mkWorkspaceB

theorem viewFilesBA_eq (v : FView) : viewFilesBA v = viewFilesB v := by
  unfold viewFilesBA viewFilesB
  dsimp only
  cases TreeK.flatten ⟨(v.get treePath).treeOps.toList⟩ with
  | none => rfl
  | some t =>
    dsimp only
    congr 1
    congr 1
    funext x
    rw [fileLines_A]
    cases v.fileLinesA x.1 with
    | none => rfl
    | some ls =>
      simp only [Option.map_some, List.map_map]
      congr 2
      rw [← joinBA_eq]
      simp only [List.map_map]
      rfl

/-- `priorLandingWB` rendering each candidate's view with `viewFilesBA`. -/
def priorLandingWBA (st : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base)
    (files : WorkspaceB) : Option ChangeId :=
  let W := mkWorkspaceB files
  st.main.toList.find? fun i => match st.changes[i]? with
    | some c => c.info.agent == ag && c.info.intent == it && c.deps == baseDeps b &&
        (match viewFilesBA (st.changeView i) with
         | some F => eqWB F W || (p4ShapeB F W && p4LandedOnB st (pre i) i b files)
         | none => false)
    | none => false

@[csimp] theorem priorLandingWB_eq_A : @priorLandingWB = @priorLandingWBA := by
  funext st pre ag it b files
  unfold priorLandingWB priorLandingWBA
  simp only [viewFilesBA_eq]
  congr 1

end Mochi.Impl.Agent
