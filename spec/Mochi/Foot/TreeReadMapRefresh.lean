import Mochi.Foot.TreeReadMapState

/-! Refresh's path and byte observations are invariant under the shared tree
past projection. No projected reader is asserted to satisfy `Rd.Agrees`. -/
namespace Mochi.Foot.TreeRefreshMap
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Forge.HeadTree Mochi.Foot.TreeReadMap

def replyViewMap (g : Tree.Op → Tree.Op) (v : ReplyRd.View) : ReplyRd.View :=
  {v with tree := v.tree.map g}

theorem replySnap (g : Tree.Op → Tree.Op) (R : Rd) (i : ChangeId) :
    ReplyRd.snap (reader g R) i = TreeReadMap.get g (ReplyRd.snap R i) := by
  funext p
  change (if R.main.contains i then TreeReadMap.get g (R.snap i) p else FRC.empty p) =
    TreeReadMap.get g (fun q => if R.main.contains i then R.snap i q else FRC.empty q) p
  cases h : R.main.contains i <;> cases p <;> simp [h,TreeReadMap.get,TreePastCut.frc_empty]

theorem replyView (g : Tree.Op → Tree.Op) (R : Rd) (on : Option ChangeId) :
    ReplyRd.view (reader g R) on = replyViewMap g (ReplyRd.view R on) := by
  have hh : (reader g R).head = TreeReadMap.get g R.head := rfl
  cases on <;> simp only [ReplyRd.view,replyViewMap,replySnap,hh,get_treeOps]
  all_goals rfl

theorem replyFile (g : Tree.Op → Tree.Op) (v : ReplyRd.View)
    (K : Keeps v.tree g) (p : List String) :
    ReplyRd.fileAt (replyViewMap g v) p = ReplyRd.fileAt v p := by
  simp only [ReplyRd.fileAt,replyViewMap,flatten_map K,liveFiles_map K.id K.raw]

theorem replyPaths (g : Tree.Op → Tree.Op) (v : ReplyRd.View) (K : Keeps v.tree g) :
    RefreshRd.paths (replyViewMap g v) = RefreshRd.paths v := by
  simp only [RefreshRd.paths,replyViewMap,flatten_map K,liveFiles_map K.id K.raw]

theorem replyKeeps (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (on : Option ChangeId) :
    Keeps (ReplyRd.view R on).tree g := by
  exact base_keeps V on

theorem replyFileAt (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (on : Option ChangeId) (p : List String) :
    ReplyRd.fileAt (ReplyRd.view (reader g R) on) p = ReplyRd.fileAt (ReplyRd.view R on) p := by
  rw [replyView,replyFile g _ (replyKeeps g R V on)]

theorem changedPaths (g : Tree.Op → Tree.Op) (u v : ReplyRd.View)
    (Ku : Keeps u.tree g) (Kv : Keeps v.tree g) :
    RefreshRd.changedPaths (replyViewMap g u) (replyViewMap g v) = RefreshRd.changedPaths u v := by
  simp only [RefreshRd.changedPaths,replyPaths g u Ku,replyPaths g v Kv,
    replyFile g u Ku,replyFile g v Kv]

theorem changed (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (n h : ChangeId) :
    RefreshRd.changed (reader g R) n h = RefreshRd.changed R n h := by
  simp only [RefreshRd.changed,replyView]
  exact changedPaths g _ _ (replyKeeps g R V _) (replyKeeps g R V _)

theorem moved (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (n h : ChangeId) (reads : Bytes) :
    RefreshRd.moved (reader g R) n h reads = RefreshRd.moved R n h reads := by
  simp only [RefreshRd.moved,replyFileAt g R V]

theorem liveKeys (g : Tree.Op → Tree.Op) (T : List Tree.Op) (K : Keeps T g) :
    Agent.liveKeys (T.map g) = Agent.liveKeys T := by
  simp only [Agent.liveKeys,TreePastCut.lenientTree_map K,liveFiles_map K.id K.raw]

theorem recreated (g : Tree.Op → Tree.Op) (T U : List Tree.Op) (KT : Keeps T g) (KU : Keeps U g) :
    Agent.recreated (T.map g) (U.map g) = Agent.recreated T U := by
  simp only [Agent.recreated,liveKeys g T KT,liveKeys g U KU]

#print axioms replyView
#print axioms replyFileAt
#print axioms changed
#print axioms moved
#print axioms recreated
end Mochi.Foot.TreeRefreshMap
