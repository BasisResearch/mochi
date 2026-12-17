import Mochi.Foot.TreeReadMapState

namespace Mochi.Foot.TreeReadMap
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Forge Mochi.Forge.HeadTree

def mapView (g : Tree.Op → Tree.Op) (v : ReplyRd.View) : ReplyRd.View :=
  {v with tree := v.tree.map g}

def mapSrc (g : Tree.Op → Tree.Op) (s : Repo.Src) : Repo.Src :=
  {s with tree := s.tree.map g}

theorem replyView (g : Tree.Op → Tree.Op) (R : Rd) (on : Option ChangeId) :
    ReplyRd.view (reader g R) on = mapView g (ReplyRd.view R on) := by
  have he (A : Rd) : ReplyRd.view A on =
      ⟨(baseGetRd A on treePath).treeOps.toList,fun f => do
        let ids ← ReplyRd.flat A (baseGetRd A on (fileKey f)).asLines
        ids.mapM fun x => (A.text x).map fun b => (x,b.toList)⟩ := by cases on <;> rfl
  rw [he,he]
  simp only [baseGet,get_treeOps,get_fileKey,mapView]
  rfl

theorem tabView (g : Tree.Op → Tree.Op) (R : Rd) (tab : Option TabI) (on : Option ChangeId) :
    ReplyTabView.view tab (reader g R) on = mapView g (ReplyTabView.view tab R on) := by
  simp only [ReplyTabView.view,baseGet,get_treeOps,fileLinesTab_map,mapView]

theorem source (g : Tree.Op → Tree.Op) (R : Rd) (S : List (Change Mochi.Impl.R)) :
    ReplyRd.src (reader g R) S = mapSrc g (ReplyRd.src R S) := by
  simp only [ReplyRd.src,mapSrc]
  have hh : (reader g R).head = get g R.head := rfl
  rw [hh,get_treeOps]
  rfl

theorem livePairs (g : Tree.Op → Tree.Op) (v : ReplyRd.View) (K : Keeps v.tree g) :
    ReplyRd.livePairs (mapView g v) = ReplyRd.livePairs v := by
  simp only [ReplyRd.livePairs,mapView,flatten_map K,liveFiles_map K.id K.raw]

theorem decls (g : Tree.Op → Tree.Op) (v : ReplyRd.View) (K : Keeps v.tree g) :
    ReplyRd.declsV (mapView g v) = ReplyRd.declsV v := by
  unfold ReplyRd.declsV
  rw [livePairs g v K]
  rfl

theorem linesOf (g : Tree.Op → Tree.Op) (v : ReplyRd.View) (K : Keeps v.tree g) (p : List String) :
    ReplyRd.linesOfV (mapView g v) p = ReplyRd.linesOfV v p := by
  unfold ReplyRd.linesOfV
  rw [livePairs g v K]
  rfl

theorem declReads (g : Tree.Op → Tree.Op) (v : ReplyRd.View) (K : Keeps v.tree g)
    (c : Change Mochi.Impl.R) (span : List String → List Nat → List Nat) :
    NativeThin.declReadsIndexed (mapView g v) c span = NativeThin.declReadsIndexed v c span := by
  simp only [NativeThin.declReadsIndexed,decls g v K,linesOf g v K]

theorem fileAt (g : Tree.Op → Tree.Op) (v : ReplyRd.View) (K : Keeps v.tree g) (p : List String) :
    ReplyRd.fileAt (mapView g v) p = ReplyRd.fileAt v p := by
  simp only [ReplyRd.fileAt,mapView,flatten_map K,liveFiles_map K.id K.raw]

theorem srcFiles (g : Tree.Op → Tree.Op) (s : Repo.Src) (K : Keeps s.tree g) :
    Repo.files (mapSrc g s) = Repo.files s := by
  simp only [Repo.files,mapSrc,flatten_map K,liveFiles_map K.id K.raw]

theorem pathOf (g : Tree.Op → Tree.Op) (s : Repo.Src) (K : Keeps s.tree g) (f : Nat) :
    Api.pathOf (mapSrc g s) f = Api.pathOf s f := by
  simp only [Api.pathOf,srcFiles g s K]

theorem keyPath (g : Tree.Op → Tree.Op) (s : Repo.Src) (K : Keeps s.tree g) (p : Path) :
    Agent.keyPath (mapSrc g s) p = Agent.keyPath s p := by
  have hp : Api.pathOf (mapSrc g s) = Api.pathOf s := funext (pathOf g s K)
  unfold Agent.keyPath
  simp only [hp]
  simp only [mapSrc,List.length_map,TreePastCut.lastPath_map K.id K.raw]

theorem showKey (g : Tree.Op → Tree.Op) (s : Repo.Src) (K : Keeps s.tree g) (p : Path) :
    Agent.showKey (mapSrc g s) p = Agent.showKey s p := by
  have hp : Api.pathOf (mapSrc g s) = Api.pathOf s := funext (pathOf g s K)
  unfold Agent.showKey
  simp only [hp]
  simp only [mapSrc,List.length_map,TreePastCut.lastPath_map K.id K.raw]

theorem pathOrInode (g : Tree.Op → Tree.Op) (s : Repo.Src) (K : Keeps s.tree g) (f : Nat) :
    Agent.pathOrInode (mapSrc g s) f = Agent.pathOrInode s f := by
  simp only [Agent.pathOrInode,lastPathOf,mapSrc,List.length_map,TreePastCut.lastPath_map K.id K.raw]

theorem label (g : Tree.Op → Tree.Op) (R : Rd) (i : ChangeId) :
    ReplyRd.label (reader g R) i = ReplyRd.label R i := rfl

theorem agent (g : Tree.Op → Tree.Op) (R : Rd) (i : ChangeId) :
    ReplyRd.agent (reader g R) i = ReplyRd.agent R i := rfl

theorem hunks (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (s : Repo.Src) (K : Keeps s.tree g) (c : Change Mochi.Impl.R) (r : Report) :
    ReplyRd.reportHunksW (reader g R) (mapSrc g s) c r = ReplyRd.reportHunksW R s c r := by
  have kv (on) : Keeps (ReplyRd.view R on).tree g := by
    exact base_keeps V on
  have hk : Agent.keyPath (mapSrc g s) = Agent.keyPath s := funext (keyPath g s K)
  simp only [ReplyRd.reportHunksW,replyView,hk,fileAt g _ (kv _),sides]

theorem reportJ (g : Tree.Op → Tree.Op) (R : Rd) (s : Repo.Src) (K : Keeps s.tree g)
    (c : Change Mochi.Impl.R) (r : Report) :
    ReplyRd.reportJ (mapSrc g s) (reader g R) c r = ReplyRd.reportJ s R c r := by
  simp only [ReplyRd.reportJ,ReplyRd.staleJ,showKey g s K,agent]

theorem reportLines (g : Tree.Op → Tree.Op) (R : Rd) (s : Repo.Src) (K : Keeps s.tree g) (r : Report) :
    ReplyRd.reportLines (mapSrc g s) (reader g R) r = ReplyRd.reportLines s R r := by
  have hk : Agent.showKey (mapSrc g s) = Agent.showKey s := funext (showKey g s K)
  simp only [ReplyRd.reportLines,hk,label]

theorem events (g : Tree.Op → Tree.Op) (R : Rd) (s : Repo.Src) (K : Keeps s.tree g)
    (now : Nat) (ws : String) (c : Change Mochi.Impl.R) (r : Report) :
    ReplyRd.landEvents now ws (mapSrc g s) (reader g R) c r = ReplyRd.landEvents now ws s R c r := by
  simp only [ReplyRd.landEvents,reportJ g R s K,ReplyRd.staleJ,showKey g s K,agent]

theorem clean (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (p : Path) :
    ReportRd.clean (reader g R) p = ReportRd.clean R p := by
  cases p with
  | nil =>
    have hh : (reader g R).head = get g R.head := rfl
    simp only [ReportRd.clean,hh,get_treeOps,flatten_map V.1]
  | cons k ks => rfl

theorem report (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (cache : KeyCache) (cid : ChangeId) :
    NativeThin.report cache (reader g R) cid = NativeThin.report cache R cid := by
  have hs (c : Change Mochi.Impl.R) : ReportRd.staleKeys cache (reader g R) c = ReportRd.staleKeys cache R c := rfl
  have hm : (reader g R).main = R.main := rfl
  have ho : (reader g R).obj = R.obj := rfl
  simp only [NativeThin.report,hm,ho,hs,clean g R V]

#print axioms hunks
#print axioms report
end Mochi.Foot.TreeReadMap
