import Mochi.Foot.TreeReadMapReply

namespace Mochi.Foot.TreeReadMap
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Forge Mochi.Forge.HeadTree

theorem spanTab (g : Tree.Op → Tree.Op) (R : Rd) (v : ReplyRd.View) (K : Keeps v.tree g)
    (c : Change Mochi.Impl.R) (P : ChangeId → Bool) :
    LandSpan.spanTab (reader g R) (mapView g v) c P = LandSpan.spanTab R v c P := by
  simp only [LandSpan.spanTab,LandSpan.spanFrom,mapView,flatten_map K,liveFiles_map K.id K.raw]
  rfl

theorem dropped (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (cache : KeyCache) (c : Change Mochi.Impl.R) :
    LandDrops.own cache (reader g R) c = LandDrops.own cache R c := by
  have ht (fs : List Nat) : LandDrops.targets (reader g R) fs = LandDrops.targets R fs := by
    have hh : (reader g R).head = get g R.head := rfl
    cases fs with
    | nil => rfl
    | cons f fs => simp only [LandDrops.targets,hh,get_treeOps,LandDrops.targetFilter,placeOf_map V.1]
  simp only [LandDrops.own,LandDrops.on,ht]
  rfl

theorem staleVia (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (inp : Input) (files : WorkspaceB) (r : Report) :
    ResolveRd.staleViaRead (reader g R) inp files r = ResolveRd.staleViaRead R inp files r := by
  have hb (b) : baseOnRd (reader g R) b = baseOnRd R b := rfl
  have hv (b) : ReplyRd.fileAt (ReplyRd.view (reader g R) (baseOnRd (reader g R) b).1) =
      ReplyRd.fileAt (ReplyRd.view R (baseOnRd R b).1) := by
    rw [hb,replyView]
    exact funext (fileAt g _ (base_keeps V _))
  have hk : Agent.keyPath (ReplyRd.src (reader g R) []) = Agent.keyPath (ReplyRd.src R []) := by
    rw [source]
    exact funext (keyPath g _ V.1)
  simp only [ResolveRd.staleViaRead,hv,hk]

theorem callback (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (inp : Input) (files : WorkspaceB) (json : Bool) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String)) :
    NativeLand.callback inp files json gr fc un mg (reader g R) = NativeLand.callback inp files json gr fc un mg R := by
  have he : ResolveRd.fieldsRead (reader g R) inp files json fc un mg (fun _ _ => ([],[],exitOk)) =
      ResolveRd.fieldsRead R inp files json fc un mg (fun _ _ => ([],[],exitOk)) := by
    funext c r
    simp only [ResolveRd.fieldsRead,staleVia g R V]
  unfold NativeLand.callback
  rw [he]

theorem replyIndexed (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (tab : Option TabI) (cache : KeyCache) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : FState → List (Change Mochi.Impl.R) → Change Mochi.Impl.R → Report →
      List Action × List (String × Mochi.Forge.Json.J) × Nat)
    (lost : List (List String × String)) (retry : Bool)
    (rep : Except String (FState × Change Mochi.Impl.R × Report)) :
    ReplyTabPlan.replyIndexed tab cache (reader g R) inp json ws dir cid extra lost retry rep =
      ReplyTabPlan.replyIndexed tab cache R inp json ws dir cid extra lost retry rep := by
  have hk (on) : Keeps (ReplyTabView.view tab R on).tree g := base_keeps V on
  have hs : Keeps (ReplyRd.src R []).tree g := V.1
  have hm : (reader g R).main = R.main := rfl
  have hp (i) : ReplyRd.pastKeys cache (reader g R) i = ReplyRd.pastKeys cache R i := rfl
  have hi (i q) : ReplyRd.inPastScan (reader g R) i q = ReplyRd.inPastScan R i q := rfl
  have hw (inM c P rs) : ReplyRd.witnesses (reader g R) inM c P rs = ReplyRd.witnesses R inM c P rs := rfl
  have hl : ReplyRd.label (reader g R) = ReplyRd.label R := rfl
  cases rep with
  | error e => rfl
  | ok x =>
    rcases x with ⟨st,c,r⟩
    simp only [ReplyTabPlan.replyIndexed,ReplyTabPlan.replyIndexedWith,source,hp,hi,hm,tabView,spanTab g R _ (hk _),
      declReads g _ (hk _),hw,dropped g R V,agent,hl,pathOrInode g _ hs,
      hunks g R V _ hs,reportJ g R _ hs,reportLines g R _ hs,events g R _ hs]
    simp only [mapSrc,TreePastCut.treeConflicts_map hs]

theorem replyDirect (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (tab : Option TabI) (cache : KeyCache) (inp : Input) (json : Bool) (ws dir : String) (cid : ChangeId)
    (extra : PreviewRd.ReadExtra) (lost : List (List String × String)) (retry : Bool)
    (c : Change Mochi.Impl.R) (r : Report) :
    ReplyTabPlan.replyDirect tab cache (reader g R) inp json ws dir cid extra lost retry c r =
      ReplyTabPlan.replyDirect tab cache R inp json ws dir cid extra lost retry c r :=
  replyIndexed g R V tab cache inp json ws dir cid _ lost retry _

#print axioms replyIndexed
end Mochi.Foot.TreeReadMap
