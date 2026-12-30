import Mochi.Foot.ConflictsPaths
import Mochi.Foot.DropMeta
import Mochi.Foot.ConflictLazyReads

namespace Mochi.Foot.ConflictsDrops
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

def dropped (cache : KeyCache) (R : Rd) : List (Nat × List ChangeId) :=
  match ReplyRd.writtenKeys cache R (fun _ => true) with
  | [] => []
  | fs@(_::_) => DropMeta.onTargets cache R
      (ConflictsMeta.targetFilter (R.head treePath).treeOps.toList fs)

theorem dropped_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) :
    dropped cache R = ConflictsBound.droppedKeys cache R := by
  simp only [dropped,ConflictsBound.droppedKeys,DropMeta.onTargets_eq cache R hc]
  rfl

def items (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) : Except String (List Item) :=
  let src := ReplyRd.src R []
  let L := ConflictsMeta.labelsKeys cache R
  let fo := Repo.files src
  let cf := ConflictsBound.conflictFiles R
  let dr := dropped cache R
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
    let SR := Thunk.mk fun _ => ConflictReadPaths.reads R src fo
    let path := ConflictReadPaths.indexedPath (ConflictReadPaths.make fo)
      (lastLocMap src.tree) (src.tree.length + 1)
    .ok (common ++ rows.filterMap fun (i,fs) => ConflictLazyReads.landingWith R L SW SR path fo cf dr tc es adj n R.main.toList i fs)

theorem items_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (rows : List (ChangeId × List Flag)) :
    items cache R rows = ConflictsPaths.items cache R rows := by
  simp only [items,ConflictsPaths.items,dropped_eq cache R hc,ConflictReadPaths.indexedPath_eq,ConflictLazyReads.landingWith_eq,Thunk.get]
  rfl

/-- The items of one publication, which is what the whole reply is a rendering of.
A daemon computes this once per generation (`Daemon.confAt`) and renders both the
text and the JSON reply from it: the tables under `items` are a function of the
store alone, so recomputing them per request cost 7 s and 3 GB on production's
2,118 changes while the rows themselves cost the other half. -/
def itemsOf (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) :
    Except String (List Item) :=
  items cache (ResolveRoots.memoRoot {} R) rows

/-- `plan` as a rendering of `itemsOf`, so a memo of the items answers both modes. -/
def planWith (its : Except String (List Item)) (json : Bool) : Plan :=
  ConflictsRd.finish json (itemsActs json its)

@[noinline] def plan (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (json : Bool) : Plan :=
  let Q := ResolveRoots.memoRoot {} R
  ConflictsRd.finish json (itemsActs json (items cache Q rows))

theorem planWith_itemsOf (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (json : Bool) : planWith (itemsOf cache R rows) json = plan cache R rows json := rfl

theorem plan_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (rows : List (ChangeId × List Flag)) (json : Bool) :
    plan cache R rows json = ConflictsPaths.plan cache R rows json := by
  simp only [plan,ConflictsPaths.plan,ResolveRoots.memoRoot_eq,items_eq cache R hc]

theorem plan_eq_stream (cache : KeyCache) {R : Rd} {st : FState}
    (hR : R.Agrees st) (I : st.Inv) (hc : cache.Valid R)
    (rows : List (ChangeId × List Flag)) (json : Bool) :
    plan cache R rows json = ConflictsStream.plan R rows json := by
  rw [plan_eq cache R hc]
  exact ConflictsPaths.plan_eq_stream cache hR I hc rows json

#print axioms planWith_itemsOf
#print axioms dropped_eq
#print axioms items_eq
#print axioms plan_eq
#print axioms plan_eq_stream
end Mochi.Foot.ConflictsDrops
