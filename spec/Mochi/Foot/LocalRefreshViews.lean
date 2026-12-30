import Mochi.Foot.PreviewKeys
import Mochi.Foot.ReportKeys
import Mochi.Foot.LocalFlatRead
import Mochi.Foot.RefreshHeadDocs
namespace Mochi.Foot.LocalRefreshViews
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge
open Mochi.Foot.RefreshByteViews
set_option maxHeartbeats 2000000

def view (t : TabI) (R : Rd) (i : Nat) : RefreshByteViews.View :=
  ⟨(baseGetRd R (some i) treePath).treeOps.toList,fun f => fileLinesTab (some t) R (some i) f⟩

theorem view_eq (t : TabI) (R : Rd) (ht : LocalFlatRead.Exact R t) (i : Nat) :
    view t R i = RefreshByteViews.view R (some i) := by
  unfold view RefreshByteViews.view
  simp only [LocalFlatRead.lines_eq R t ht]
  rfl

theorem changed_self (c : Cache) : changed c c = [] := by
  simp [changed,eqOptions_eq]

theorem changed_version_eq (R : Rd) (n h : Nat) :
    (if n = h then [] else changed
      (cache (Thunk.mk fun _ => RefreshByteViews.view R (some n)))
      (cache (Thunk.mk fun _ => RefreshByteViews.view R (some h)))) =
    changed (cache (Thunk.mk fun _ => RefreshByteViews.view R (some n)))
      (cache (Thunk.mk fun _ => RefreshByteViews.view R (some h))) := by
  split
  · next he => subst h; exact (changed_self _).symm
  · rfl

def readResult (tn th : TabI) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (R A : Rd) (n h : ChangeId)
    (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  let nc := cache (Thunk.mk fun _ => view tn R n)
  let hc := cache (Thunk.mk fun _ => view th R h)
  let dir := wsDir ws
  if !r.conflicts.isEmpty then
    let src2 := ReplyRd.src A []
    let (_, sds) := ReplyRd.reportHunksW A src2 c r
    let cs := r.conflicts.map (showKey src2)
    (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
        ("error", .str "your edits conflict with main; land them (mochi land), then resolve"),
        ("conflicts", .arr (cs.map .str)),
        ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
          ("workspace", .str (RefreshRd.agentC A i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
     else [.err s!"refresh refused: your edits conflict with main in {", ".intercalate cs}; land them (mochi land), then resolve\n"] ++
      sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {RefreshRd.labelC A i}'s side\n{d}\n") ++
    [.exit exitFlagged]
  else
  -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
  -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
  let W0 := RefreshRd.viewFilesAnyB A none
  let hconf := (RefreshRd.conflictFilesRead A ++ RefreshRd.conflictFilesLenientRead A).map (·.2) ++ ((treeConflicts (ReplyRd.src A []).tree).eraseDups.filterMap
    fun f => lastPathOf (ReplyRd.src A []) f)
  -- the workspace's own bytes at a path this view does not have (`keptEdits`)
  let lost := recreated (baseGetRd R (some n) treePath).treeOps.toList
    (baseGetRd A none treePath).treeOps.toList
  let W1 := RefreshRd.dropViewB W0 files (fun p => (lookupList nc p).map joinLines) lost
  let kept := RefreshRd.keptEditsB files (fun p => (lookupList nc p).map joinLines) W1
  let W := W1 ++ kept
  let keptP := kept.map (·.1)
  let moved := (parseReads inp.reads).filter fun p => !eqOptions (lookup nc p) (lookup hc p)
  if !moved.isEmpty then
    failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
  else
  let src := ReplyRd.src R []
  let based := RefreshRd.based R n ws
  let ch := if n = h then [] else changed nc hc
  let shown := ch.filter (· ∈ based)
  let others := ch.filter (· ∉ based)
  let hs := shown.map fun p => (p, Report.hunks ((lookupList nc p).getD []) ((lookupList hc p).getD []))
  let opn := RefreshRd.openItems R rows (wsId ws)
  RefreshRd.syncActsB dir files W ++
  refreshMark dir ((baseGetRd R (some h)) treePath).treeOps.toList (Base.change h) ++
  (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("from", .num n),
      ("base", .num h),
      ("changed", .arr (hs.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])),
      ("also_changed", .arr (others.map fun p => .str (pathStr p))),
      ("kept", .arr (keptP.map fun p => .str (pathStr p))),
      ("open", .arr (opn.map .str)), ("conflicted", .arr (hconf.map fun p => .str (pathStr p))),
      ("exit", .num exitOk)])]
   else [say s!"workspace {wsId ws} moved from change {n} to change {h}, keeping its edits\n"] ++
    hconf.map (fun p => say s!"conflicted on main: {pathStr p} (your workspace has one side; mochi conflicts)\n") ++
    hs.map (fun (p, d) => say s!"--- {pathStr p}: changed (your last read -> main)\n{d}\n") ++
    (if others.isEmpty then [] else [say s!"also changed: {", ".intercalate (others.map pathStr)}\n"]) ++
    (if keptP.isEmpty then [] else
      [say s!"kept: your edits to {", ".intercalate (keptP.map pathStr)} are in no file on main: another landing removed or re-created it without them, so they are still in your workspace and not on your new base; land them (mochi land) to open them as conflict items, or delete the file if main's removal is right\n"]) ++
    (if opn.isEmpty then [] else
      [say s!"next: run your tests here, then mochi resolve {" ".intercalate opn} --workspace {wsId ws}\n"])) ++
  [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]


@[noinline] def readResultMemo (tn th : TabI) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (R A : Rd) (n h : ChangeId)
    (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  let nc := cache (Thunk.mk fun _ => view tn R n)
  let hc := cache (Thunk.mk fun _ => view th R h)
  let dir := wsDir ws
  if !r.conflicts.isEmpty then
    let src2 := ReplyRd.src A []
    let (_, sds) := ReplyRd.reportHunksW A src2 c r
    let cs := r.conflicts.map (showKey src2)
    (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
        ("error", .str "your edits conflict with main; land them (mochi land), then resolve"),
        ("conflicts", .arr (cs.map .str)),
        ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
          ("workspace", .str (RefreshRd.agentC A i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
     else [.err s!"refresh refused: your edits conflict with main in {", ".intercalate cs}; land them (mochi land), then resolve\n"] ++
      sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {RefreshRd.labelC A i}'s side\n{d}\n") ++
    [.exit exitFlagged]
  else
  -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
  -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
  let docs := RefreshHeadDocs.doc A (RefreshHeadDocs.table A)
  let W0 := RefreshHeadDocs.view A docs
  let hconf := (RefreshHeadDocs.conflictFiles A docs ++ RefreshHeadDocs.conflictFilesLenient A docs).map (·.2) ++ ((treeConflicts (ReplyRd.src A []).tree).eraseDups.filterMap
    fun f => lastPathOf (ReplyRd.src A []) f)
  -- the workspace's own bytes at a path this view does not have (`keptEdits`)
  let lost := recreated (baseGetRd R (some n) treePath).treeOps.toList
    (baseGetRd A none treePath).treeOps.toList
  let W1 := RefreshRd.dropViewB W0 files (fun p => (lookupList nc p).map joinLines) lost
  let kept := RefreshRd.keptEditsB files (fun p => (lookupList nc p).map joinLines) W1
  let W := W1 ++ kept
  let keptP := kept.map (·.1)
  let moved := (parseReads inp.reads).filter fun p => !eqOptions (lookup nc p) (lookup hc p)
  if !moved.isEmpty then
    failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
  else
  let src := ReplyRd.src R []
  let based := RefreshRd.based R n ws
  let ch := if n = h then [] else changed nc hc
  let shown := ch.filter (· ∈ based)
  let others := ch.filter (· ∉ based)
  let hs := shown.map fun p => (p, Report.hunks ((lookupList nc p).getD []) ((lookupList hc p).getD []))
  let opn := RefreshRd.openItems R rows (wsId ws)
  RefreshRd.syncActsB dir files W ++
  refreshMark dir ((baseGetRd R (some h)) treePath).treeOps.toList (Base.change h) ++
  (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("from", .num n),
      ("base", .num h),
      ("changed", .arr (hs.map fun (p, d) => .obj [("path", .str (pathStr p)), ("diff", .str d)])),
      ("also_changed", .arr (others.map fun p => .str (pathStr p))),
      ("kept", .arr (keptP.map fun p => .str (pathStr p))),
      ("open", .arr (opn.map .str)), ("conflicted", .arr (hconf.map fun p => .str (pathStr p))),
      ("exit", .num exitOk)])]
   else [say s!"workspace {wsId ws} moved from change {n} to change {h}, keeping its edits\n"] ++
    hconf.map (fun p => say s!"conflicted on main: {pathStr p} (your workspace has one side; mochi conflicts)\n") ++
    hs.map (fun (p, d) => say s!"--- {pathStr p}: changed (your last read -> main)\n{d}\n") ++
    (if others.isEmpty then [] else [say s!"also changed: {", ".intercalate (others.map pathStr)}\n"]) ++
    (if keptP.isEmpty then [] else
      [say s!"kept: your edits to {", ".intercalate (keptP.map pathStr)} are in no file on main: another landing removed or re-created it without them, so they are still in your workspace and not on your new base; land them (mochi land) to open them as conflict items, or delete the file if main's removal is right\n"]) ++
    (if opn.isEmpty then [] else
      [say s!"next: run your tests here, then mochi resolve {" ".intercalate opn} --workspace {wsId ws}\n"])) ++
  [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]


theorem readResultMemo_eq (tn th rows inp files json ws R A n h c r) :
    readResultMemo tn th rows inp files json ws R A n h c r =
      readResult tn th rows inp files json ws R A n h c r := by
  unfold readResultMemo readResult
  simp only [RefreshHeadDocs.view_eq _ _ (RefreshHeadDocs.doc_eq _),
    RefreshHeadDocs.conflictFiles_eq _ _ (RefreshHeadDocs.doc_eq _),
    RefreshHeadDocs.conflictFilesLenient_eq _ _ (RefreshHeadDocs.doc_eq _)]

@[csimp] theorem readResult_eq_memo : @readResult = @readResultMemo := by
  funext tn th rows inp files json ws R A n h c r
  exact (readResultMemo_eq tn th rows inp files json ws R A n h c r).symm

#print axioms readResultMemo_eq
#print axioms readResult_eq_memo


theorem readResult_eq (tn th : TabI) (rows inp files json ws R A n h c r)
    (hn : LocalFlatRead.Exact R tn) (hh : LocalFlatRead.Exact R th) :
    readResult tn th rows inp files json ws R A n h c r =
      RefreshByteViews.readResult rows inp files json ws R A n h c r := by
  unfold readResult RefreshByteViews.readResult
  rw [view_eq tn R hn,view_eq th R hh]
  dsimp only
  rw [changed_version_eq]

open ReportFlagsThin in
theorem withIndex_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (cid : ChangeId) :
    withIndex (ReportRd.staleKeys cache) R cid = report R cid := by
  simp only [withIndex,report,ReportRd.staleKeys_eq cache R hc]

def resultWith (tn th : TabI) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (R A : Rd) (n h cid : ChangeId) (o : CObj) (cache : KeyCache) : List Action :=
  match ReportFlagsThin.withIndex (ReportRd.staleKeys cache) A cid with
  | .error e => failA json e
  | .ok r =>
    let c := if r.conflicts.isEmpty then Thin.expandT o else (ReportRd.change A cid).getD (Thin.expandT o)
    readResult tn th rows inp files json ws R A n h c r

def result (tn th : TabI) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (R A : Rd) (n h cid : ChangeId) (o : CObj) : List Action :=
  resultWith tn th rows inp files json ws R A n h cid o ⟨{}⟩

theorem resultWith_eq (tn th : TabI) (rows inp files json ws R A n h cid o)
    (hn : LocalFlatRead.Exact R tn) (hh : LocalFlatRead.Exact R th)
    (cache : KeyCache) (hc : cache.Valid A) :
    resultWith tn th rows inp files json ws R A n h cid o cache =
      RefreshByteViews.result rows inp files json ws R A n h cid o := by
  simp only [resultWith,RefreshByteViews.result,withIndex_eq cache A hc,readResult_eq tn th _ _ _ _ _ _ _ _ _ _ _ hn hh]
  rfl

theorem result_eq (tn th : TabI) (rows inp files json ws R A n h cid o)
    (hn : LocalFlatRead.Exact R tn) (hh : LocalFlatRead.Exact R th) :
    result tn th rows inp files json ws R A n h cid o =
      RefreshByteViews.result rows inp files json ws R A n h cid o := by
  exact resultWith_eq _ _ _ _ _ _ _ _ _ _ _ _ _ hn hh ⟨{}⟩ (by intro i m hm; simp at hm)

theorem snapshot_eq (t : TabI) (R : Rd) (ht : LocalFlatRead.Exact R t)
    (W : WorkspaceB) (n : Nat) (ag it : String) (rd : List (List String)) :
    SnapshotArrays.snapshot (some t) R {} W (some n) ag it rd =
      SnapshotArrays.snapshot none R {} W (some n) ag it rd := by
  have he : PatchFlatLand.fileLines (some t) R {} (some n) = PatchFlatLand.fileLines none R {} (some n) := by
    funext f
    simp only [PatchFlatLand.fileLines,Std.HashMap.isEmpty_empty,ite_true]
    exact LocalFlatRead.lines_eq R t ht n f
  unfold SnapshotArrays.snapshot
  rw [he]

def singleCleanWith (tn th : TabI) (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (n h : Nat) (cache : KeyCache) : Option (List Action) :=
  if !R.main.contains n then none else
  if !wfB (mkWorkspaceB files).paths then none else
  let o := SnapshotArrays.snapshot (some tn) R {} (mkWorkspaceB files) (some n) (wsId ws) "refresh" []
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewKeys.result cache R o
  some (resultWith tn th rows inp files json ws R A n h o.id o (cache.add o))

def singleClean (tn th : TabI) (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws : String) (n h : Nat) : Option (List Action) :=
  singleCleanWith tn th R rows inp files json ws n h ⟨{}⟩

theorem singleClean_indexed (tn th : TabI) (R rows inp files json ws n h)
    (hn : LocalFlatRead.Exact R tn) (hh : LocalFlatRead.Exact R th)
    (cache : KeyCache) (hc : cache.Valid R) :
    singleCleanWith tn th R rows inp files json ws n h cache =
      RefreshByteViews.singleClean R rows inp files json ws n h := by
  simp only [singleCleanWith,RefreshByteViews.singleClean,snapshot_eq tn R hn,
    PreviewKeys.result_eq cache R _ hc,
    resultWith_eq tn th _ _ _ _ _ _ _ _ _ _ _ hn hh _ (KeyCache.add_result_valid cache R hc _)]

theorem singleClean_eq (tn th : TabI) (R rows inp files json ws n h)
    (hn : LocalFlatRead.Exact R tn) (hh : LocalFlatRead.Exact R th) :
    singleClean tn th R rows inp files json ws n h =
      RefreshByteViews.singleClean R rows inp files json ws n h := by
  exact singleClean_indexed _ _ _ _ _ _ _ _ _ _ hn hh _ (by intro i m hm; simp at hm)

theorem undecided_eq (t : TabI) (R : Rd) (ht : LocalFlatRead.Exact R t) (i : Nat) :
    undecidedTab (some t) R (some i) [] = undecidedRd R (some i) [] := by
  unfold undecidedTab undecidedRd
  dsimp only
  simp only [LocalFlatRead.lines_eq R t ht]
  rfl

#print axioms singleClean_eq
end Mochi.Foot.LocalRefreshViews
