import Mochi.Foot.TreeReadMapRefresh
import Mochi.Foot.TreeReadMapActions
import Mochi.Foot.LocalResolveKeys

/-! Resolve and refresh item observations under the shared tree projection. -/
namespace Mochi.Foot.TreeReadMapResolve
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge
open Mochi.Forge.HeadTree Mochi.Foot.TreeReadMap

def sourceMap (g : Tree.Op → Tree.Op) (src : Repo.Src) : Repo.Src := {src with tree := src.tree.map g}

theorem files (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g) :
    Repo.files (sourceMap g src) = Repo.files src := by
  simp only [Repo.files,sourceMap,flatten_map K,liveFiles_map K.id K.raw]

theorem pathOf (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g) (f : Nat) :
    Api.pathOf (sourceMap g src) f = Api.pathOf src f := by
  simp only [Api.pathOf,files g src K]

theorem lastPathOf (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g) (f : Nat) :
    Agent.lastPathOf (sourceMap g src) f = Agent.lastPathOf src f := by
  simp only [Agent.lastPathOf,pathOf g src K,sourceMap,List.length_map,
    TreePastCut.lastPath_map K.id K.raw]

theorem gone (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g) (f : Nat) :
    Agent.gone (sourceMap g src) f = Agent.gone src f := by
  simp only [Agent.gone,sourceMap,placeOf_map K]

theorem pathOrInode (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g) (f : Nat) :
    Agent.pathOrInode (sourceMap g src) f = Agent.pathOrInode src f := by
  simp only [Agent.pathOrInode,lastPathOf g src K]

theorem treeItem (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g) (f : Nat) :
    Agent.treeItem (sourceMap g src) f = Agent.treeItem src f := by
  simp only [Agent.treeItem,pathOrInode g src K]

theorem droppedItem (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g)
    (f : Nat) (cs : List ChangeId) :
    Agent.droppedItem (sourceMap g src) f cs = Agent.droppedItem src f cs := by
  unfold Agent.droppedItem
  rw [pathOrInode g src K]
  rfl

theorem conflicts (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g) :
    Repo.conflicts (sourceMap g src) = Repo.conflicts src := by
  unfold Repo.conflicts
  rw [files g src K]
  rfl

theorem conflictFiles (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g) :
    conflictFilesOn (sourceMap g src) = conflictFilesOn src := by
  simp only [conflictFilesOn,conflicts g src K,pathOf g src K]

theorem conflictFilesLenient (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g) :
    conflictFilesLenientOn (sourceMap g src) = conflictFilesLenientOn src := by
  unfold conflictFilesLenientOn
  rw [files g src K,conflicts g src K]
  simp only [sourceMap,TreePastCut.lenientTree_map K]

theorem dropped (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g) :
    readDropped (sourceMap g src) = readDropped src := by
  have hg : Agent.gone (sourceMap g src) = Agent.gone src := funext (gone g src K)
  simp only [readDropped,hg]
  rfl

/-- Non-tree reads remain definitionally identical; tree operations are mapped. -/
theorem source (g : Tree.Op → Tree.Op) (R : Rd) (S : List (Change Mochi.Impl.R)) :
    readSource (reader g R) S = sourceMap g (readSource R S) := by
  have hh : (reader g R).head = get g R.head := rfl
  simp only [readSource,sourceMap,hh,get_treeOps]
  rfl

theorem keyPathQ (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g)
    (fo : Option (List (Nat × List String))) (p : Path) :
    Agent.keyPathQ (sourceMap g src) fo p = Agent.keyPathQ src fo p := by
  simp only [Agent.keyPathQ,sourceMap,List.length_map,TreePastCut.lastPath_map K.id K.raw]

theorem showKeyQ (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g)
    (fo : Option (List (Nat × List String))) (p : Path) :
    Agent.showKeyQ (sourceMap g src) fo p = Agent.showKeyQ src fo p := by
  simp only [Agent.showKeyQ,sourceMap,List.length_map,TreePastCut.lastPath_map K.id K.raw]

theorem staleJQ (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g)
    (fo : Option (List (Nat × List String))) (S : List (Change Mochi.Impl.R)) (wit) :
    Agent.staleJQ (sourceMap g src) fo S wit = Agent.staleJQ src fo S wit := by
  simp only [Agent.staleJQ,showKeyQ g src K]

theorem rereadBQ (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g)
    (fo : Option (List (Nat × List String))) (reads : List Path) (p : Path) :
    Agent.rereadBQ (sourceMap g src) fo reads p = Agent.rereadBQ src fo reads p := by
  have he : Agent.keyPathQ (sourceMap g src) fo = Agent.keyPathQ src fo :=
    funext (keyPathQ g src K fo)
  simp only [Agent.rereadBQ,he]

theorem resolvedByR (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g)
    (fo : Option (List (Nat × List String))) (S : List (Change Mochi.Impl.R))
    (M : List ChangeId) (c : Change Mochi.Impl.R) (wit) (reach) :
    Agent.resolvedByR (sourceMap g src) fo S M c wit reach = Agent.resolvedByR src fo S M c wit reach := by
  have he : Agent.rereadBQ (sourceMap g src) fo = Agent.rereadBQ src fo :=
    funext fun rs => funext (rereadBQ g src K fo rs)
  simp only [Agent.resolvedByR,he]

theorem landingItem (g : Tree.Op → Tree.Op) (src : Repo.Src) (K : Keeps src.tree g)
    (fo : Option (List (Nat × List String))) (cf : List (Nat × List String))
    (dr : List (Nat × List ChangeId)) (S : List (Change Mochi.Impl.R))
    (M : List ChangeId) (reach) (i : ChangeId) (fs : List Flag) :
    landingItemOnQ (sourceMap g src) fo cf dr S M reach i fs = landingItemOnQ src fo cf dr S M reach i fs := by
  have he : Agent.resolvedByR (sourceMap g src) fo S M = Agent.resolvedByR src fo S M :=
    funext fun c => funext fun wit => funext fun reach => resolvedByR g src K fo S M c wit reach
  have hj : Agent.staleJQ (sourceMap g src) fo S = Agent.staleJQ src fo S := funext (staleJQ g src K fo S)
  have hq : Agent.showKeyQ (sourceMap g src) fo = Agent.showKeyQ src fo := funext (showKeyQ g src K fo)
  simp only [landingItemOnQ,he,hj,hq]
  simp only [sourceMap,TreePastCut.treeConflicts_map K]

theorem readItems (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (rows : List (ChangeId × List Flag)) :
    Foot.readItems (reader g R) rows = Foot.readItems R rows := by
  let src := readSource R (readStore R)
  have K : Keeps src.tree g := V.1
  have hS : readStore (reader g R) = readStore R := rfl
  have hM : (reader g R).main = R.main := rfl
  have ht : (sourceMap g src).tree = src.tree.map g := rfl
  have hi : Agent.treeItem (sourceMap g src) = Agent.treeItem src := funext (treeItem g src K)
  have hd : Agent.droppedItem (sourceMap g src) = Agent.droppedItem src :=
    funext fun f => funext (droppedItem g src K f)
  have hl (fo cf dr S M reach) : landingItemOnQ (sourceMap g src) fo cf dr S M reach =
      landingItemOnQ src fo cf dr S M reach :=
    funext fun i => funext (landingItem g src K fo cf dr S M reach i)
  simp only [Foot.readItems,hS,hM,source]
  rw [conflictFiles g src K,conflictFilesLenient g src K,ht,TreePastCut.treeConflicts_map K,
    hi,hd,dropped g src K,files g src K,hl]

theorem selectedItems (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (ids : List String) (rows : List (ChangeId × List Flag)) :
    ResolveSelected.items ids (reader g R) rows = ResolveSelected.items ids R rows := by
  rw [ResolveSelected.items_eq,ResolveSelected.items_eq,readItems g R V]

theorem openItems (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (rows : List (ChangeId × List Flag)) (ws : String) :
    RefreshRd.openItems (reader g R) rows ws = RefreshRd.openItems R rows ws := by
  simp only [RefreshRd.openItems,readItems g R V]

theorem selectedExtra (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String) (ids : List String)
    (c : Change Mochi.Impl.R) (r : Report) :
    ResolveSelected.extra (reader g R) rows now ws ids c r = ResolveSelected.extra R rows now ws ids c r := by
  simp only [ResolveSelected.extra,selectedItems g R V]

theorem replySource (g : Tree.Op → Tree.Op) (R : Rd) (S : List (Change Mochi.Impl.R)) :
    ReplyRd.src (reader g R) S = sourceMap g (ReplyRd.src R S) := by
  have ht : ((reader g R).head treePath).treeOps.toList =
      (R.head treePath).treeOps.toList.map g := get_treeOps g R.head
  unfold ReplyRd.src sourceMap
  rw [ht]
  rfl

theorem staleVia (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (inp : Input) (files : WorkspaceB) (r : Report) :
    ResolveRd.staleViaRead (reader g R) inp files r = ResolveRd.staleViaRead R inp files r := by
  have hb (b : Base) : baseOnRd (reader g R) b = baseOnRd R b := by cases b <;> rfl
  have hf (on : Option ChangeId) : ReplyRd.fileAt (ReplyRd.view (reader g R) on) =
      ReplyRd.fileAt (ReplyRd.view R on) := funext (TreeRefreshMap.replyFileAt g R V on)
  have K : Keeps (ReplyRd.src R []).tree g := V.1
  have hk : keyPath (sourceMap g (ReplyRd.src R [])) = keyPath (ReplyRd.src R []) := by
    have hp : Api.pathOf (sourceMap g (ReplyRd.src R [])) = Api.pathOf (ReplyRd.src R []) :=
      funext (pathOf g _ K)
    funext p
    simp only [Agent.keyPath,hp]
    simp only [sourceMap,List.length_map,TreePastCut.lastPath_map K.id K.raw]
  unfold ResolveRd.staleViaRead
  simp only [hb,hf,replySource,hk]

theorem fieldsRead (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (inp : Input) (files : WorkspaceB) (json : Bool)
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) (extra : PreviewRd.ReadExtra) :
    ResolveRd.fieldsRead (reader g R) inp files json fc un mg extra =
      ResolveRd.fieldsRead R inp files json fc un mg extra := by
  funext c r
  simp only [ResolveRd.fieldsRead,staleVia g R V]

theorem callback (g : Tree.Op → Tree.Op) (R A : Rd) (V : Valid g A)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (ids : List String) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) :
    ResolveSelected.callback (reader g R) rows inp files json ws ids gr fc un mg (reader g A) =
      ResolveSelected.callback R rows inp files json ws ids gr fc un mg A := by
  have he (rs now ws ids) : ResolveSelected.extra (reader g A) rs now ws ids =
      ResolveSelected.extra A rs now ws ids :=
    funext fun c => funext (selectedExtra g A V rs now ws ids c)
  funext c r
  dsimp only [ResolveSelected.callback]
  rw [he,fieldsRead g A V]
  rfl

#print axioms callback
#print axioms readItems
#print axioms selectedItems
#print axioms openItems
#print axioms selectedExtra

#print axioms files
#print axioms dropped
#print axioms source
#print axioms landingItem
end Mochi.Foot.TreeReadMapResolve
