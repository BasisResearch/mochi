import Mochi.Foot.LocalQueryResolve

namespace Mochi.Foot.TreeQueryRefresh
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge
open Mochi.Foot.TreeReadMap
open Mochi.Forge.HeadTree
set_option maxHeartbeats 2000000

theorem conflictFiles (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) :
    RefreshRd.conflictFilesRead (reader g R) = RefreshRd.conflictFilesRead R := by
  rw [RefreshRd.conflictFilesRead_eq,RefreshRd.conflictFilesRead_eq]
  have hs : readStore (reader g R) = readStore R := rfl
  rw [hs,TreeReadMapResolve.source]
  exact TreeReadMapResolve.conflictFiles g _ V.1

theorem conflictFilesLenient (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) :
    RefreshRd.conflictFilesLenientRead (reader g R) = RefreshRd.conflictFilesLenientRead R := by
  rw [RefreshRd.conflictFilesLenientRead_eq,RefreshRd.conflictFilesLenientRead_eq]
  have hs : readStore (reader g R) = readStore R := rfl
  rw [hs,TreeReadMapResolve.source]
  exact TreeReadMapResolve.conflictFilesLenient g _ V.1

theorem based (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (n : Nat) (ws : String) :
    RefreshRd.based (reader g R) n ws = RefreshRd.based R n ws := by
  have hk : Agent.keyPath (ReplyRd.src (reader g R) []) = Agent.keyPath (ReplyRd.src R []) := by
    rw [TreeReadMap.source]
    exact funext (TreeReadMap.keyPath g _ V.1)
  simp only [RefreshRd.based,hk]
  rfl

theorem modesText (g : Tree.Op → Tree.Op) (tops : List Tree.Op) (K : Keeps tops g)
    (files : List (Tree.Inode × List String)) :
    Agent.modesText (tops.map g) files = Agent.modesText tops files := by
  simp only [Agent.modesText,TreePastCut.modeOf_map K]

theorem refreshMark (g : Tree.Op → Tree.Op) (tops : List Tree.Op) (K : Keeps tops g)
    (dir : String) (b : Base) :
    Agent.refreshMark dir (tops.map g) b = Agent.refreshMark dir tops b := by
  simp only [Agent.refreshMark,TreePastCut.lenientTree_map K,liveFiles_map K.id K.raw,modesText g tops K]

theorem refreshMarkRead (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (on : Option ChangeId) (dir : String) (b : Base) :
    Agent.refreshMark dir ((baseGetRd (reader g R) on) treePath).treeOps.toList b =
      Agent.refreshMark dir ((baseGetRd R on) treePath).treeOps.toList b := by
  simp only [TreeReadMap.baseGet,get_treeOps,refreshMark g _ (base_keeps V on)]

theorem readResult (g : Tree.Op → Tree.Op) (R A : Rd) (VR : Valid g R) (VA : Valid g A)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB) (json : Bool)
    (ws : String) (n h : ChangeId) (c : Change Mochi.Impl.R) (r : Report) :
    RefreshRd.readResult rows inp files json ws (reader g R) (reader g A) n h c r =
      RefreshRd.readResult rows inp files json ws R A n h c r := by
  have hfile (on) : ReplyRd.fileAt (ReplyRd.view (reader g R) on) = ReplyRd.fileAt (ReplyRd.view R on) :=
    funext (TreeRefreshMap.replyFileAt g R VR on)
  have hchange : RefreshRd.changedIndexed (ReplyRd.view (reader g R) (some n))
      (ReplyRd.view (reader g R) (some h)) =
      RefreshRd.changedIndexed (ReplyRd.view R (some n)) (ReplyRd.view R (some h)) := by
    simpa only [RefreshRd.changedIndexed_eq,RefreshRd.changed] using TreeRefreshMap.changed g R VR n h
  have hlost : recreated (baseGetRd (reader g R) (some n) treePath).treeOps.toList
      (baseGetRd (reader g A) none treePath).treeOps.toList =
      recreated (baseGetRd R (some n) treePath).treeOps.toList
        (baseGetRd A none treePath).treeOps.toList := by
    simp only [TreeReadMap.baseGet,get_treeOps,
      TreeRefreshMap.recreated g _ _ (base_keeps VR (some n)) (base_keeps VA none)]
  have hshow : Agent.showKey (mapSrc g (ReplyRd.src A [])) = Agent.showKey (ReplyRd.src A []) :=
    funext (TreeReadMap.showKey g _ VA.1)
  have hlast : Agent.lastPathOf (mapSrc g (ReplyRd.src A [])) = Agent.lastPathOf (ReplyRd.src A []) :=
    funext (TreeReadMapResolve.lastPathOf g _ VA.1)
  have hag (i) : RefreshRd.agentC (reader g A) i = RefreshRd.agentC A i := rfl
  have hlab (i) : RefreshRd.labelC (reader g A) i = RefreshRd.labelC A i := rfl
  have hs : Keeps (ReplyRd.src A []).tree g := VA.1
  unfold RefreshRd.readResult
  simp only [hfile,hchange,hlost,based g R VR,TreeReadMap.viewAny g A VA,
    conflictFiles g A VA,conflictFilesLenient g A VA,TreeReadMap.source,refreshMarkRead g R VR,
    TreeReadMap.hunks g A VA (ReplyRd.src A []) hs,hshow,hlast,hag,hlab,TreeReadMapResolve.openItems g R VR]
  simp only [mapSrc,TreePastCut.treeConflicts_map hs]

theorem byteResult (g : Tree.Op → Tree.Op) (R A : Rd) (VR : Valid g R) (VA : Valid g A)
    (rows inp files json ws n h c r) :
    RefreshByteViews.readResult rows inp files json ws (reader g R) (reader g A) n h c r =
      RefreshByteViews.readResult rows inp files json ws R A n h c r := by
  rw [RefreshByteViews.readResult_eq,RefreshByteViews.readResult_eq,readResult g R A VR VA]

theorem flagsReport (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (cid : ChangeId) :
    ReportFlagsThin.report (reader g R) cid = ReportFlagsThin.report R cid := by
  have hs (c) : ReportRd.stale (reader g R) c = ReportRd.stale R c := rfl
  have hm : (reader g R).main = R.main := rfl
  simp only [ReportFlagsThin.report,ReportFlagsThin.withIndex,hm,hs,TreeReadMap.clean g R V]
  rfl

theorem result (g : Tree.Op → Tree.Op) (R A : Rd) (VR : Valid g R) (VA : Valid g A)
    (rows inp files json ws n h cid o) :
    RefreshByteViews.result rows inp files json ws (reader g R) (reader g A) n h cid o =
      RefreshByteViews.result rows inp files json ws R A n h cid o := by
  have hc : ReportRd.change (reader g A) cid = ReportRd.change A cid := rfl
  unfold RefreshByteViews.result
  rw [flagsReport g A VA,hc]
  cases ReportFlagsThin.report A cid with
  | error e => rfl
  | ok r => exact byteResult g R A VR VA _ _ _ _ _ _ _ _ _

theorem undecided (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (on : Option ChangeId) (ids : List String) :
    undecidedRd (reader g R) on ids = undecidedRd R on ids := by
  have he (Q : Rd) : undecidedTab none Q on ids = undecidedRd Q on ids := by cases on <;> rfl
  rw [← he,← he,TreeReadMap.undecided g R V]

theorem postSides (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (inp : Input) (files : WorkspaceB) (ws : String) (n h : Nat) (acts : List Action) :
    RefreshRd.postSidesRd (reader g R) inp files ws n h acts =
      RefreshRd.postSidesRd R inp files ws n h acts := by
  have hs (fs) : RefreshRd.sideWritesRd (reader g R) h (wsDir ws) fs =
      RefreshRd.sideWritesRd R h (wsDir ws) fs := by
    simp only [RefreshRd.sideWritesRd,TreeReadMap.baseGet,get_fileKey,TreeReadMap.fileLines,TreeReadMap.sides]
  simp only [RefreshRd.postSidesRd,undecided g R V,TreeReadMap.viewAny g R V,hs]

theorem readPlan (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (inp : Input) (files : WorkspaceB) (ws : String) (n h : Nat) (acts : List Action) :
    RefreshRd.readPlan (reader g R) inp files ws n h acts = RefreshRd.readPlan R inp files ws n h acts := by
  have hp : RefreshRd.postSidesRd (reader g R) inp files ws n h = RefreshRd.postSidesRd R inp files ws n h :=
    funext (postSides g R V inp files ws n h)
  simp only [RefreshRd.readPlan,hp]

theorem singleClean {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) {limit : Nat} (hlim : limit ≤ st.nextId)
    (H : TreePastSafe.ReadsSafe index limit R)
    (B : TreePastSafe.KeyBound index limit) (rows inp files json ws n h) :
    RefreshByteViews.singleClean (reader (TreePastSafe.retain index) R) rows inp files json ws n h =
      RefreshByteViews.singleClean R rows inp files json ws n h := by
  let g := TreePastSafe.retain index
  have V := TreePastSafe.valid H
  have hm : (reader g R).main = R.main := rfl
  have hh : (reader g R).hasObj = R.hasObj := rfl
  dsimp only [g] at hm hh
  unfold RefreshByteViews.singleClean
  simp only [hm,hh,RefreshByteViews.snapshot_arrays_eq,TreeQueryResolve.snapshot_map (TreePastSafe.retain index) R V]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      ·
        let o := snapshotObjRd R (mkWorkspaceB files) (some n) (wsId ws) "refresh" []
        have hf : ∀ e ∈ o.edits, limit ≤ e.id := by
          dsimp only [o]
          rw [snapshotObjRd_eq hR I]
          exact fun e he => Nat.le_trans hlim ((LandFresh.snapshotB_ids _ _ _ _ _ _ _).1 e he)
        have fixed := TreePastSafe.fresh_fixed (R := R) B hf
        have Vp : Valid g (PreviewRd.result R o) := TreePastSafe.valid (TreePastSafe.after_safe H o
          (TreePastSafe.fresh_safe (R := R) B hf) _ _)
        have hres := result g R (PreviewRd.result R o) V Vp rows inp files json ws n h o.id o
        dsimp only [g,o] at hres fixed
        rw [TreeReadMap.result (TreePastSafe.retain index) (TreePastSafe.retain_id index) R _ fixed]
        rw [hres]

theorem tryPlan_single {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st)
    (index : Std.HashMap Nat Tree.Inode) (H : TreePastSafe.ReadsSafe index st.nextId R)
    (B : TreePastSafe.KeyBound index st.nextId) (rows now ws json inp n h)
    (hb : Base.parse (InputB.base inp).toList = some (.change n)) (hf : frontierRd R = [h])
    (hn : undecidedRd R (some n) [] = []) (hh : undecidedRd R (some h) [] = []) :
    RefreshByteViews.tryPlan (reader (TreePastSafe.retain index) R) rows now ws json inp =
      RefreshByteViews.tryPlan R rows now ws json inp := by
  let g := TreePastSafe.retain index
  have V := TreePastSafe.valid H
  have hm : (reader g R).main = R.main := rfl
  have hfront : frontierRd (reader g R) = frontierRd R := rfl
  have hp (inp files n h) : RefreshRd.readPlan (reader g R) inp files ws n h = RefreshRd.readPlan R inp files ws n h :=
    funext (readPlan g R V inp files ws n h)
  dsimp only [g] at hm hfront hp
  simp only [RefreshByteViews.tryPlan,hb,hm,RefreshByteViews.routeAll,hfront,hf,
    RefreshByteViews.singleAny,undecided (TreePastSafe.retain index) R V,hn,hh,
    List.isEmpty_nil,Bool.not_true,Bool.or_self,Bool.false_eq_true,ite_false,
    singleClean I hR index (Nat.le_refl _) H B,hp]

theorem extras (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (ws : String) (n : Nat) (files : WorkspaceB) (json : Bool) :
    ResolveSidesRd.extras ws n files (reader g R) json = ResolveSidesRd.extras ws n files R json := by
  have hs (fs) : ResolveSidesRd.sideWrites (reader g R) (wsDir ws) fs = ResolveSidesRd.sideWrites R (wsDir ws) fs := by
    have hh : (reader g R).head = get g R.head := rfl
    simp only [ResolveSidesRd.sideWrites,hh,get_fileKey,TreeReadMap.fileLines,TreeReadMap.sides]
  simp only [ResolveSidesRd.extras,ResolveSidesRd.conflicts,conflictFiles g R V,conflictFilesLenient g R V,hs]
  rfl

theorem addSides (g : Tree.Op → Tree.Op) (D : StoreRd) (V : Valid g D.reads) (req : ReqB) (p : Plan) :
    ResolveSidesRd.addB req (.ok {D with reads := reader g D.reads}) p =
      ResolveSidesRd.addB req (.ok D) p := by
  cases req with
  | other r => rfl
  | agent cmd inp =>
    cases cmd <;> simp only [ResolveSidesRd.addB,ResolveSidesRd.add,extras g D.reads V]

theorem seen (g : Tree.Op → Tree.Op) (D : StoreRd) (req : ReqB) (p : Plan) :
    ResolveSeen.reads req (.ok {D with reads := reader g D.reads}) p =
      ResolveSeen.reads req (.ok D) p := by
  rfl

#print axioms readResult
#print axioms result
end Mochi.Foot.TreeQueryRefresh
