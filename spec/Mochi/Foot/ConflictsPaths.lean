import Mochi.Foot.ConflictReadPaths
import Mochi.Foot.ConflictsMemo

namespace Mochi.Foot.ConflictsPaths
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

def items (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let src := ReplyRd.src R []
  let L := ConflictsMeta.labelsKeys cache R
  let fo := Repo.files src
  let cf := ConflictsBound.conflictFiles R
  let dr := ConflictsBound.droppedKeys cache R
  let tc := treeConflicts src.tree
  let common := cf.map (fun (f,p) => fileItem f p) ++ tc.eraseDups.map (treeItem src) ++
    dr.map (fun (f,cs) => ConflictsStream.droppedItem R L src f cs)
  match rows with
  | [] => .ok common
  | _ :: _ =>
    let es := ConflictsMeta.edgesKeys cache R
    let adj := adjOf es
    let n := L.length+1
    let SW := ConflictsMeta.writesKeys cache R
    let SR := ConflictReadPaths.reads R src fo
    .ok (common ++ rows.filterMap fun (i,fs) => ConflictsMeta.landing R L SW SR src fo cf dr tc es adj n R.main.toList i fs)

theorem items_eq (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) :
    items cache R rows = ConflictsBound.itemsKeys cache R rows := by
  simp only [items,ConflictsBound.itemsKeys,ConflictReadPaths.reads_eq]
  rfl

@[noinline] def plan (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (json : Bool) : Plan :=
  let Q := ResolveRoots.memoRoot {} R
  ConflictsRd.finish json (itemsActs json (items cache Q rows))

theorem plan_eq (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) (json : Bool) :
    plan cache R rows json = ConflictsMemo.planKeys cache R rows json := by
  simp only [plan,ConflictsMemo.planKeys,ConflictsBound.planKeys,items_eq]

theorem plan_eq_stream (cache : KeyCache) {R : Rd} {st : FState}
    (hR : R.Agrees st) (I : st.Inv) (hc : cache.Valid R)
    (rows : List (ChangeId × List Flag)) (json : Bool) :
    plan cache R rows json = ConflictsStream.plan R rows json := by
  rw [plan_eq]
  exact ConflictsMemo.planKeys_eq_stream cache hR I hc rows json

#print axioms items_eq
#print axioms plan_eq
#print axioms plan_eq_stream
end Mochi.Foot.ConflictsPaths
