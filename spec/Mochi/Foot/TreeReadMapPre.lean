import Mochi.Foot.TreeReadMap

namespace Mochi.Foot.TreeReadMap
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Disk
open Mochi.Forge.HeadTree

theorem writeCache (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (tab : Option TabI) (on : Option ChangeId) :
    WriteReadCache.cache tab (reader g R) on = WriteReadCache.cache tab R on := by
  simp only [WriteReadCache.cache,baseGet,viewLive g _ (base_keeps V on),fileLinesTab_map]

theorem writeCacheA (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (tab : Option TabI) (on : Option ChangeId) :
    WriteReadCache.cacheA tab (reader g R) on = WriteReadCache.cacheA tab R on := by
  simp only [WriteReadCache.cacheA,baseGet,viewLive g _ (base_keeps V on),fileLinesTab_map]

theorem replacedReads (g : Tree.Op → Tree.Op) {T U : List Tree.Op} (KT : Keeps T g) (KU : Keeps U g)
    (old new : List String → Option (List Bytes)) :
    Agent.replacedReads (T.map g) (U.map g) old new = Agent.replacedReads T U old new := by
  simp only [Agent.replacedReads,Agent.liveKeys,TreePastCut.lenientTree_map KT,TreePastCut.lenientTree_map KU,
    liveFiles_map KT.id KT.raw,liveFiles_map KU.id KU.raw,List.map_map,List.all_map,Function.comp_def,KT.id,KT.raw]

theorem graph (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (tab : Option TabI)
    (inp : Input) (files : WorkspaceB) (on : Option ChangeId) (rd : List (List String)) :
    WriteReadCache.graphA tab (reader g R) inp files on rd = WriteReadCache.graphA tab R inp files on rd := by
  have hh : (reader g R).head = get g R.head := rfl
  simp only [WriteReadCache.graphA,writeCacheA g R V,baseGet,hh,get_treeOps,
    replacedReads g (base_keeps V on) V.1]

theorem fields (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (tab : Option TabI)
    (on : Option ChangeId) (files : WorkspaceB) :
    WriteReadCache.fields tab (reader g R) on files = WriteReadCache.fields tab R on files := by
  have hh : (reader g R).head = get g R.head := rfl
  simp only [WriteReadCache.fields,writeCache g R V,hh,typedCovered g R R.head V.1]

theorem p4Lines (g : Tree.Op → Tree.Op) (R : Rd) (tab : Option TabI) (on : Option ChangeId)
    (lf : Option (List (Tree.Inode × List String))) (p : List String) :
    P4TabRead.lines tab (reader g R) on lf p = P4TabRead.lines tab R on lf p := by
  simp only [P4TabRead.lines,fileLinesTab_map]

theorem p4Step (g : Tree.Op → Tree.Op) (R : Rd) (tab : Option TabI) (on : Option ChangeId)
    (lb lm : Option (List (Tree.Inode × List String))) (x : List String × ByteArray) :
    P4TabRead.step tab (reader g R) on lb lm x = P4TabRead.step tab R on lb lm x := by
  simp only [P4TabRead.step,p4Lines]

theorem p4On (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (tab : Option TabI)
    (files : WorkspaceB) (on : Option ChangeId) :
    P4TabRead.on tab (reader g R) files on = P4TabRead.on tab R files on := by
  have hh : (reader g R).head = get g R.head := rfl
  have hm : (reader g R).main = R.main := rfl
  simp only [P4TabRead.on,hm,baseGet,hh,viewLive g _ V.1]
  cases on with
  | none => rfl
  | some i =>
    have hs := viewLive g (baseGetRd R (some i)) (base_keeps V (some i))
    simp only [hs]
    have he : P4TabRead.step tab (reader g R) (some i) = P4TabRead.step tab R (some i) := by
      funext lb lm x
      exact p4Step g R tab (some i) lb lm x
    rw [he]

theorem retryGo (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (keys : Nat → Option ChangeKeys) (ag it : String) (b : Base) (files : WorkspaceB) (xs : List ChangeId) :
    RetryRd.goKeys keys (reader g R) ag it b files xs = RetryRd.goKeys keys R ag it b files xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hs : (reader g R).snap i = get g (R.snap i) := rfl
    simp only [RetryRd.goKeys,hs,viewFiles g R (R.snap i) (V.2 i),ih]

theorem retryFind (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (cache : KeyCache) (ag it : String) (b : Base) (files : WorkspaceB) :
    RetryRd.findKeys cache (reader g R) ag it b files = RetryRd.findKeys cache R ag it b files := by
  simp only [RetryRd.findKeys]
  exact retryGo g R V _ ag it b _ _

theorem sides (g : Tree.Op → Tree.Op) (R : Rd) (f : Nat) :
    ReplyRd.sidesW (reader g R) f = ReplyRd.sidesW R f := by
  simp only [ReplyRd.sidesW,ReplyRd.view,baseGet,get_fileKey,fileLines]
  rfl

theorem firstSide (g : Tree.Op → Tree.Op) (R : Rd) (f : Nat) :
    UntouchedRd.firstSide (reader g R) f = UntouchedRd.firstSide R f := by
  simp only [UntouchedRd.firstSide,sides,baseGet,get_fileKey,fileLines]

theorem undecided (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (tab : Option TabI) (on : Option ChangeId) (named : List String) :
    undecidedTab tab (reader g R) on named = undecidedTab tab R on named := by
  cases on with
  | none => rfl
  | some i =>
    have K := base_keeps V (some i)
    simp only [undecidedTab,baseGet,get_treeOps,TreePastCut.lenientTree_map K,
      liveFiles_map K.id K.raw,TreePastCut.treeConflicts_map K,List.length_map,
      TreePastCut.lastPath_map K.id K.raw,fileLinesTab_map]

theorem leftAlone (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (tab : Option TabI) (files : WorkspaceB) (on : Option ChangeId) :
    PatchFlatLand.leftAlone tab (reader g R) files on = PatchFlatLand.leftAlone tab R files on := by
  cases on with
  | none => rfl
  | some i =>
    have K := base_keeps V (some i)
    simp only [PatchFlatLand.leftAlone,baseGet,get_treeOps,TreePastCut.lenientTree_map K,
      liveFiles_map K.id K.raw,TreePastCut.treeConflicts_map K,fileLinesTab_map,firstSide]

theorem leftAloneIf (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (tab : Option TabI) (files : WorkspaceB) (on : Option ChangeId) (us : List (Nat × List String)) :
    PatchFlatLand.leftAloneIf tab (reader g R) files on us = PatchFlatLand.leftAloneIf tab R files on us := by
  simp only [PatchFlatLand.leftAloneIf,leftAlone g R V]

theorem patch (g : Tree.Op → Tree.Op) (R : Rd) (la : List (Nat × ChangeId)) :
    UntouchedRd.patch (reader g R) la = UntouchedRd.patch R la := by
  simp only [UntouchedRd.patch,baseGet,get_fileKey]

theorem filesAny (g : Tree.Op → Tree.Op) (R : Rd) (read : Path → FRC)
    (K : Keeps (read treePath).treeOps.toList g) :
    RefreshRd.filesAnyB (reader g R) (get g read) = RefreshRd.filesAnyB R read := by
  simp only [RefreshRd.filesAnyB,get_treeOps,TreePastCut.lenientTree_map K,
    liveFiles_map K.id K.raw,get_fileKey,fileLines,sides]

theorem viewAny (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (on : Option ChangeId) :
    RefreshRd.viewFilesAnyB (reader g R) on = RefreshRd.viewFilesAnyB R on := by
  simp only [RefreshRd.viewFilesAnyB,baseGet,filesAny g R _ (base_keeps V on)]

theorem retryAnyGo (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (keys : Nat → Option ChangeKeys) (ag it : String) (b : Base) (files : WorkspaceB) (xs : List ChangeId) :
    UntouchedRd.retryGo keys (reader g R) ag it b files xs = UntouchedRd.retryGo keys R ag it b files xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [UntouchedRd.retryGo,viewAny g R V,ih]

theorem retryAny (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R)
    (cache : KeyCache) (ag it : String) (b : Base) (files : WorkspaceB) :
    UntouchedRd.retry cache (reader g R) ag it b files = UntouchedRd.retry cache R ag it b files := by
  simp only [UntouchedRd.retry]
  exact retryAnyGo g R V _ ag it b _ _

theorem patchedGet (g : Tree.Op → Tree.Op) (read : Path → FRC) (P : SidePatch)
    (hp : P[treePath]? = none) :
    UntouchedRd.patchedGet (get g read) P = get g (UntouchedRd.patchedGet read P) := by
  funext p
  cases p <;> unfold UntouchedRd.patchedGet
  all_goals split <;> simp only [get]
  all_goals simp only [treePath] at hp
  all_goals simp only [hp,Option.getD_none]

theorem patchedRoot (read : Path → FRC) (P : SidePatch) (hp : P[treePath]? = none) :
    UntouchedRd.patchedGet read P treePath = read treePath := by
  unfold UntouchedRd.patchedGet
  split <;> simp only [hp,Option.getD_none]

theorem patchLines (g : Tree.Op → Tree.Op) (R : Rd) (tab : Option TabI)
    (P : SidePatch) (on : Option ChangeId) (f : Nat) :
    PatchFlatLand.fileLines tab (reader g R) P on f = PatchFlatLand.fileLines tab R P on f := by
  simp only [PatchFlatLand.fileLines,fileLinesTab_map,fileLines]

theorem snapshot (g : Tree.Op → Tree.Op) (R : Rd) (V : Valid g R) (tab : Option TabI)
    (P : SidePatch) (hp : P[treePath]? = none) (W : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) :
    SnapshotArrays.snapshot tab (reader g R) P W on ag it rd = SnapshotArrays.snapshot tab R P W on ag it rd := by
  have K : Keeps (UntouchedRd.patchedGet (baseGetRd R on) P treePath).treeOps.toList g := by
    rw [patchedRoot _ P hp]
    exact base_keeps V on
  have hf : frontierRd (reader g R) = frontierRd R := rfl
  have hn : (reader g R).nextId = R.nextId := rfl
  have hc : (reader g R).nextChange = R.nextChange := rfl
  have hl : PatchFlatLand.fileLines tab (reader g R) P on = PatchFlatLand.fileLines tab R P on :=
    funext (patchLines g R tab P on)
  simp only [SnapshotArrays.snapshot,baseGet,patchedGet g _ P hp,get_treeOps,
    hl,TreePastCut.liveOf_tree_map K,hf,hn,hc,TreePastCut.snapCore_tree_map K]

#print axioms fields
#print axioms p4On
#print axioms retryFind
#print axioms snapshot
end Mochi.Foot.TreeReadMap
