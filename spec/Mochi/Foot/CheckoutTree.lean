import Mochi.Foot.BasisTree
import Mochi.Foot.CheckoutSaved

/-! Checkout observes directory locations, file modes and line values. Their
query-preservation proofs avoid constructing complete tree predecessor lists,
including on conflicted checkouts and arbitrary saved rows or flat tables. -/
namespace Mochi.Foot.CheckoutTree
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote
open Mochi.Forge.HeadTree

theorem modes_map {g : Tree.Op → Tree.Op} {tops : List Tree.Op} (K : Keeps tops g) (files) :
    modesText (tops.map g) files = modesText tops files := by
  simp only [modesText,TreePastCut.modeOf_map K]

theorem sides_map (g : Tree.Op → Tree.Op) (R : Rd) :
    readSides (TreeReadMap.reader g R) = readSides R := by
  funext f
  simp only [readSides,readStore,readView,TreeReadMap.readSnap_map,TreeReadMap.get_fileKey,readLines]
  rfl

theorem acts_map (g : Tree.Op → Tree.Op) (R : Rd) (i dir x) :
    fileActsV (readSides (TreeReadMap.reader g R)) (readView (TreeReadMap.reader g R) i) dir x =
      fileActsV (readSides R) (readView R i) dir x := by
  simp only [sides_map,fileActsV,readView,TreeReadMap.readSnap_map,TreeReadMap.get_fileKey,readLines]
  rfl

theorem texts_map (g : Tree.Op → Tree.Op) (R : Rd) (tab i f) :
    Direct.fileTextsTab tab (TreeReadMap.reader g R) i f = Direct.fileTextsTab tab R i f := by
  simp only [Direct.fileTextsTab,Direct.fileTextsRd,TreeReadMap.readSnap_map,
    TreeReadMap.get_fileKey,readLinesA]
  rfl

theorem tab_map (g : Tree.Op → Tree.Op) (R : Rd) (V : TreeReadMap.Valid g R) (tab now json ws i dir marker) :
    Direct.checkoutItemsTab tab now json ws (TreeReadMap.reader g R) i dir marker =
      Direct.checkoutItemsTab tab now json ws R i dir marker := by
  have K := BasisTree.snap_keeps V i
  simp only [Direct.checkoutItemsTab,TreeReadMap.readSnap_map,TreeReadMap.get_treeOps,
    TreePastCut.lenientTree_map K,liveFiles_map K.id K.raw,TreePastCut.treeConflicts_map K,
    modes_map K,texts_map,acts_map]

theorem rows_map (g : Tree.Op → Tree.Op) (R : Rd) (V : TreeReadMap.Valid g R) (rows now json ws i dir marker) :
    Direct.checkoutItemsRows rows now json ws (TreeReadMap.reader g R) i dir marker =
      Direct.checkoutItemsRows rows now json ws R i dir marker := by
  have K := BasisTree.snap_keeps V i
  simp only [Direct.checkoutItemsRows,TreeReadMap.readSnap_map,TreeReadMap.get_treeOps,modes_map K,acts_map]
  rfl

theorem saved_map (g : Tree.Op → Tree.Op) (R : Rd) (V : TreeReadMap.Valid g R) (old tab now json ws i dir marker) :
    Direct.checkoutItemsSaved old tab now json ws (TreeReadMap.reader g R) i dir marker =
      Direct.checkoutItemsSaved old tab now json ws R i dir marker := by
  cases old with
  | none => exact tab_map g R V tab now json ws i dir marker
  | some pair =>
    rcases pair with ⟨c,rows⟩
    simp only [Direct.checkoutItemsSaved,rows_map g R V,tab_map g R V]

theorem saved_known (R : Rd) (old tab now json ws i dir marker) :
    Direct.checkoutItemsSaved old tab now json ws (TreeQueryReader.known R) i dir marker =
      Direct.checkoutItemsSaved old tab now json ws R i dir marker := by
  simp only [Direct.checkoutItemsSaved,Direct.checkoutItemsRows,Direct.checkoutItemsTab,
    Direct.fileTextsTab,Direct.fileTextsRd,fileActsV,Thunk.get,sidesFrom,sideData,
    readSides,readView,readStore,BasisTree.snap_known]
  rfl

@[noinline] def items (cache : KeyCache) (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) (dir : String) (marker : Base) : List WsNewB.Item :=
  Direct.checkoutItemsSaved old tab now json ws (SnapshotRootMemo.snapshot (BasisTree.readerAt cache R i) i) i dir marker

theorem items_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old tab now json ws i dir marker) :
    items cache old tab now json ws R i dir marker = Direct.checkoutItemsSaved old tab now json ws R i dir marker := by
  simp only [items,SnapshotRootMemo.snapshot_eq,BasisTree.readerAt_eq,BasisTree.reader_eq hl I hR cache hc,
    TreeQueryFast.reader_eq,TreeQueryReader.reader_eq cache hl I hR hc]
  rw [saved_map _ _ (TreePastSafe.valid (TreeQueryReader.known_safe I hR)),saved_known]

@[noinline] def actions (cache : KeyCache) (old : Option FlatBootReuse.SavedRows) (tab : Option TabI)
    (now : Nat) (json : Bool) (ws : String) (R : Rd) (i : Nat) : List Action :=
  ((items cache old tab now json ws R i (wsDir ws) (.change i)).map WsNewB.Item.toAct).dropLast ++
    [event now "workspace_new" [("workspace", .str ws), ("base", (Base.change i).toJ)], .exit exitOk]

theorem actions_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old tab now json ws i) :
    actions cache old tab now json ws R i =
      ((Direct.checkoutItemsSaved old tab now json ws R i (wsDir ws) (.change i)).map WsNewB.Item.toAct).dropLast ++
        [event now "workspace_new" [("workspace", .str ws), ("base", (Base.change i).toJ)], .exit exitOk] := by
  simp only [actions,items_eq hl I hR cache hc]

#print axioms modes_map
#print axioms sides_map
#print axioms acts_map
#print axioms texts_map
#print axioms tab_map
#print axioms rows_map
#print axioms saved_map
#print axioms saved_known
#print axioms items_eq
#print axioms actions_eq
end Mochi.Foot.CheckoutTree
