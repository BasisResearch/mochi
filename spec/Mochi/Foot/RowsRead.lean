import Mochi.Foot.ReplyWriters
import Mochi.Foot.CliRead
import Mochi.Remote.HistoriesP

namespace Mochi.Foot.RowsRead
open Mochi.Impl Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Repo Mochi.Forge.LogF

def rowsSource (src : Repo.Src) : List ChangeInfo :=
  let Ms := Std.HashSet.ofList (Fold.mergeIds src.store)
  let E := Fold.depEdges src.store
  let O := E.filter fun e => Ms.contains e.1
  let mainS := Std.HashSet.ofList src.main
  (src.store.filter fun c => !Ms.contains c.id).map fun c =>
    ⟨c.id,foldDepsO O Ms c.deps,c.writes.eraseDups,c.info.agent,c.info.intent,mainS.contains c.id⟩

theorem rowsSource_eq (src : Repo.Src) : rowsSource src = Repo.changes src := by
  unfold rowsSource Repo.changes
  dsimp only
  have hp : (fun c : Change R => decide (c.id ∉ Fold.mergeIds src.store)) =
      (fun c => !(Std.HashSet.ofList (Fold.mergeIds src.store)).contains c.id) := by
    funext c
    rw [contains_ofList_iff]
    by_cases h : c.id ∈ Fold.mergeIds src.store <;> simp [h]
  rw [hp]
  congr 1
  funext c
  simp only [ChangeInfo.folded,ChangeInfo.of,Fold.foldedDeps,foldDeps_O,contains_ofList_iff]

def rowsObjects (os : List CObj) (main : List ChangeId) : List ChangeInfo :=
  let Ms := Std.HashSet.ofList ((os.filter cIsMerge).map (·.id))
  let E := os.flatMap fun o => o.deps.map (o.id,·)
  let O := E.filter fun e => Ms.contains e.1
  let mainS := Std.HashSet.ofList main
  (os.filter fun o => !Ms.contains o.id).map fun o =>
    ⟨o.id,foldDepsO O Ms o.deps,(o.edits.map cpath).eraseDups,o.info.agent,o.info.intent,mainS.contains o.id⟩

theorem rowsObjects_eq (os : List CObj) (main : List ChangeId) (src : Repo.Src)
    (hs : src.store = os.map Thin.expandT) (hm : src.main = main) : rowsObjects os main = Repo.changes src := by
  unfold Repo.changes
  rw [hs,hm,mergeIds_objs,List.filter_map,List.map_map]
  unfold rowsObjects
  simp only
  have hp : (fun c => decide (c.id ∉ (List.filter cIsMerge os).map (·.id))) ∘ Thin.expandT =
      fun o => !(Std.HashSet.ofList ((List.filter cIsMerge os).map (·.id))).contains o.id := by
    funext o
    simp only [Function.comp,contains_ofList_iff,Thin.expandT]
    by_cases h : o.id ∈ List.map (fun x => x.id) (List.filter cIsMerge os) <;> simp [h]
  rw [hp]
  congr 1
  funext o
  have hw : (o.edits.map cpath) = (Thin.expandT o).writes := by
    simp only [Change.writes,Thin.expandT,List.map_map]
    congr 1
    funext e
    exact (thinEdit_path e).symm
  simp only [Function.comp,ChangeInfo.folded,ChangeInfo.of,Fold.foldedDeps,mergeIds_objs,
    depEdges_objs,foldDeps_O,hw,contains_ofList_iff]
  rfl

structure Seed where
  id : ChangeId
  deps : List ChangeId
  writes : List Path
  agent : String
  intent : String
  merge : Bool

def seed (o : CObj) : Seed :=
  ⟨o.id,o.deps,(o.edits.map cpath).eraseDups,o.info.agent,o.info.intent,cIsMerge o⟩

def rowsSeeds (ss : List Seed) (main : List ChangeId) : List ChangeInfo :=
  let Ms := Std.HashSet.ofList ((ss.filter (·.merge)).map (·.id))
  let E := ss.flatMap fun o => o.deps.map (o.id,·)
  let O := E.filter fun e => Ms.contains e.1
  let mainS := Std.HashSet.ofList main
  (ss.filter fun o => !Ms.contains o.id).map fun o =>
    ⟨o.id,foldDepsO O Ms o.deps,o.writes,o.agent,o.intent,mainS.contains o.id⟩

theorem rowsSeeds_map_eq (os main) : rowsSeeds (os.map seed) main = rowsObjects os main := by
  simp only [rowsSeeds,rowsObjects,List.filter_map,List.map_map,List.flatMap_map,Function.comp_def,seed]

def rows (R : Rd) : List ChangeInfo :=
  rowsSeeds (R.storeOrder.toList.filterMap fun i => (R.obj i).map seed) R.main.toList

theorem rows_eq (R : Rd) : rows R = Repo.changes (ReplyRd.src R (ReplyRd.store R)) := by
  have h : (R.storeOrder.toList.filterMap fun i => (R.obj i).map seed) =
      (CliReadRd.objects R).map seed := by
    simp only [CliReadRd.objects,List.map_filterMap]
  rw [rows,h,rowsSeeds_map_eq]
  apply rowsObjects_eq
  · simp only [ReplyRd.src,ReplyRd.store,CliReadRd.objects,List.map_filterMap]
  · rfl

def indexFor (src : Repo.Src) (rs : List ChangeInfo) : Mochi.Remote.Rix.Rix :=
  ⟨0,0,rs,(Repo.files src).getD [],.empty⟩

theorem historyFor_eq (src : Repo.Src) (p : List String) :
    Mochi.Remote.Rix.historyIx (indexFor src (Repo.changes src)) p = Views.history src p := by
  unfold Mochi.Remote.Rix.historyIx indexFor Views.history
  dsimp only
  congr 1
  funext c
  congr 1
  apply congrArg
  funext w
  rw [Std.HashSet.contains_ofList]

theorem historiesFor_eq (src : Repo.Src) :
    Mochi.Remote.Flat.historiesIx (indexFor src (Repo.changes src)) = Views.histories src := by
  unfold Mochi.Remote.Flat.historiesIx Views.histories Views.allPaths
  simp only [Mochi.Remote.Flat.historyK_eq,historyFor_eq]
  rfl

def index (R : Rd) : Mochi.Remote.Rix.Rix := indexFor (ReplyRd.src R []) (rows R)

theorem index_eq (R : Rd) :
    index R = indexFor (ReplyRd.src R (ReplyRd.store R))
      (Repo.changes (ReplyRd.src R (ReplyRd.store R))) := by
  rw [index,rows_eq]
  rfl

end Mochi.Foot.RowsRead
