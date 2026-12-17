import Mochi.Hot.ThunkedI

/-!
Refresh reports saved reads from the workspace's previous landing. Resolve
all their keys against one lazy live-file enumeration, retaining keyPath's
fallback to the last path of a removed file. The original refresh functions
and their statements stay unchanged; the compiler uses these equal copies.
-/

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli Mochi.Forge Mochi.Forge.Json BuiltInv BuiltMain

/-- Share the live-file enumeration, forcing it only if a key needs it. -/
def readKeyPaths (src : Repo.Src) (ks : List Path) : List (List String) :=
  let fo := Thunk.mk fun _ => Repo.files src
  ks.filterMap fun k => keyPathQ src fo.get k

theorem readKeyPaths_eq (src : Repo.Src) (ks : List Path) :
    readKeyPaths src ks = ks.filterMap (keyPath src) := by
  simp only [readKeyPaths, Thunk.get, keyPathQ_eq]

def refreshOnFHKReads (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (n h : ChangeId) :
    List Action :=
  let nc := fileCache (st.changeView n)
  let hc := fileCache (st.changeView h)
  let dir := wsDir ws
  let cid := st.nextChange
  -- conflicts on the base or on main (`undecided`): replaying the workspace's edits on a
  -- conflicted base would re-create each conflicted file from the workspace's side, and moving
  -- a workspace with edits onto a conflicted main would leave them unlandable until it is
  -- resolved; so a workspace with edits is refused, one with none moves by sync
  let us := undecided st (some n) []
  let uh := undecided st (some h) []
  if !us.isEmpty || !uh.isEmpty then
    let mine := mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")
    if mine != viewFilesAny st (st.changeView n) then
      if us.isEmpty then refuseOpen json (wsId ws) uh else
      failA json (s!"refresh refused: your base (change {n}) has conflicts (" ++
        ", ".intercalate (us.map fun (f, p) => s!"F{f} {pathStr p}") ++
        ") and your workspace has edits on it. Resolve them (write what all sides meant, then mochi resolve F<n> ... --workspace " ++
        wsId ws ++ "), or make a workspace on main (mochi workspace new NAME --base head) and copy your edits into it")
    else if !((parseReads inp.reads).filter fun p => nc.lookup p != hc.lookup p).isEmpty then
      failA json "refresh refused: since your last landing you read files main has changed; make a workspace on main"
    else
      syncActs dir inp.files (viewFilesAny st (st.changeView h)) ++
      refreshMark dir ((st.changeView h).get treePath).treeOps.toList (Base.change h) ++
      (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("from", .num n),
          ("base", .num h), ("conflicted", .arr (uh.map fun (_, p) => .str (pathStr p))), ("exit", .num exitOk)])]
       else [say s!"workspace {wsId ws} moved from change {n} to change {h} (it had no edits)\n"] ++
         uh.map fun (_, p) => say s!"conflicted on main: {pathStr p} (mochi conflicts)\n") ++
      [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]
  else
  let sa := landStoreOnK o l st inp.files dir (wsId ws) "refresh" [] (some n) cid
  if !snapAppends (sa.take 3) then failA json (errText sa) else
  match reportAfterK rep o l st sa cid with
  | .error e => failA json e
  | .ok (st2, c, r) =>
    if !r.conflicts.isEmpty then
      let src2 := LogF.srcH st2
      let (_, sds) := reportHunks st2 src2 c r
      let cs := r.conflicts.map (showKey src2)
      (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
          ("error", .str "your edits conflict with main; land them (mochi land), then resolve"),
          ("conflicts", .arr (cs.map .str)),
          ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
            ("workspace", .str (agentOfC st2 i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
       else [.err s!"refresh refused: your edits conflict with main in {", ".intercalate cs}; land them (mochi land), then resolve\n"] ++
        sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabelC st2 i}'s side\n{d}\n") ++
      [.exit exitFlagged]
    else
    -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
    -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
    let W0 := viewFilesAny st2 st2.headView
    let hconf := (conflictFilesH st2 ++ conflictFilesLenientH st2).map (·.2) ++ ((treeConflicts (LogF.srcH st2).tree).eraseDups.filterMap
      fun f => lastPathOf (LogF.srcH st2) f)
    -- the workspace's own bytes at a path this view does not have (`keptEdits`)
    let lost := recreated ((st.changeView n).get treePath).treeOps.toList
      ((st2.headView).get treePath).treeOps.toList
    let W1 := dropView W0 inp.files (fun p => (nc.lookup p).map joinLines) lost
    let kept := keptEdits inp.files (fun p => (nc.lookup p).map joinLines) W1
    let W := W1 ++ kept
    let keptP := kept.map (·.1)
    let moved := (parseReads inp.reads).filter fun p => nc.lookup p != hc.lookup p
    if !moved.isEmpty then
      failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
    else
    let src := LogF.srcH st
    let based := ((changeOf st n).map fun c0 =>
      if c0.info.agent == wsId ws then readKeyPaths src c0.reads else []).getD []
    let ch := changedCaches nc hc
    let shown := ch.filter (· ∈ based)
    let others := ch.filter (· ∉ based)
    let hs := shown.map fun p => (p, Report.hunks ((nc.lookup p).getD []) ((hc.lookup p).getD []))
    let opn := openOf st (wsId ws)
    syncActs dir inp.files W ++
    refreshMark dir ((st.changeView h).get treePath).treeOps.toList (Base.change h) ++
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


/-- Retain the lazy recorded-read path and use the shared conflict report. -/
@[csimp] theorem refreshOnFHKReads_eq_shared : @refreshOnFHKReads = @refreshOnFHKShared := by
  funext rep inp json ws o l st n h
  unfold refreshOnFHKReads refreshOnFHKShared
  simp only [readKeyPaths_eq, Thunk.get, keyPathV_eq, reportHunksV_eq, showKeyV_eq, headConflictPaths_eq]
  rfl


@[csimp] theorem refreshOnFHKM_eq_reads : @refreshOnFHKM = @refreshOnFHKReads := by
  funext rep inp json ws o l st n h
  unfold refreshOnFHKReads
  simp only [readKeyPaths_eq]
  rfl


/-- Keep the complete substitution after the later lazy-read registration. -/
@[csimp] theorem refreshOnFHKM_eq_shared_reads : @refreshOnFHKM = @refreshOnFHKShared :=
  refreshOnFHKM_eq_reads.trans refreshOnFHKReads_eq_shared

@[csimp] theorem refreshOnFHK_eq_shared_reads : @refreshOnFHK = @refreshOnFHKShared :=
  refreshOnFHK_eq_M.trans refreshOnFHKM_eq_shared_reads


def refreshOnFIKReads (its : FState → Except String (List Item)) (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (n h : ChangeId) :
    List Action :=
  let nc := fileCache (st.changeView n)
  let hc := fileCache (st.changeView h)
  let dir := wsDir ws
  let cid := st.nextChange
  -- conflicts on the base or on main (`undecided`): replaying the workspace's edits on a
  -- conflicted base would re-create each conflicted file from the workspace's side, and moving
  -- a workspace with edits onto a conflicted main would leave them unlandable until it is
  -- resolved; so a workspace with edits is refused, one with none moves by sync
  let us := undecided st (some n) []
  let uh := undecided st (some h) []
  if !us.isEmpty || !uh.isEmpty then
    let mine := mkWorkspace (inp.files.filter fun (p, _) => !p.contains ".mochi")
    if mine != viewFilesAny st (st.changeView n) then
      if us.isEmpty then refuseOpen json (wsId ws) uh else
      failA json (s!"refresh refused: your base (change {n}) has conflicts (" ++
        ", ".intercalate (us.map fun (f, p) => s!"F{f} {pathStr p}") ++
        ") and your workspace has edits on it. Resolve them (write what all sides meant, then mochi resolve F<n> ... --workspace " ++
        wsId ws ++ "), or make a workspace on main (mochi workspace new NAME --base head) and copy your edits into it")
    else if !((parseReads inp.reads).filter fun p => nc.lookup p != hc.lookup p).isEmpty then
      failA json "refresh refused: since your last landing you read files main has changed; make a workspace on main"
    else
      syncActs dir inp.files (viewFilesAny st (st.changeView h)) ++
      refreshMark dir ((st.changeView h).get treePath).treeOps.toList (Base.change h) ++
      (if json then [outJ (.obj [("ok", .bool true), ("workspace", .str (wsId ws)), ("from", .num n),
          ("base", .num h), ("conflicted", .arr (uh.map fun (_, p) => .str (pathStr p))), ("exit", .num exitOk)])]
       else [say s!"workspace {wsId ws} moved from change {n} to change {h} (it had no edits)\n"] ++
         uh.map fun (_, p) => say s!"conflicted on main: {pathStr p} (mochi conflicts)\n") ++
      [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]
  else
  let sa := landStoreOnK o l st inp.files dir (wsId ws) "refresh" [] (some n) cid
  if !snapAppends (sa.take 3) then failA json (errText sa) else
  match reportAfterK rep o l st sa cid with
  | .error e => failA json e
  | .ok (st2, c, r) =>
    if !r.conflicts.isEmpty then
      let src2 := LogF.srcH st2
      let (_, sds) := reportHunks st2 src2 c r
      let cs := r.conflicts.map (showKey src2)
      (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
          ("error", .str "your edits conflict with main; land them (mochi land), then resolve"),
          ("conflicts", .arr (cs.map .str)),
          ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
            ("workspace", .str (agentOfC st2 i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
       else [.err s!"refresh refused: your edits conflict with main in {", ".intercalate cs}; land them (mochi land), then resolve\n"] ++
        sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabelC st2 i}'s side\n{d}\n") ++
      [.exit exitFlagged]
    else
    -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
    -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
    let W0 := viewFilesAny st2 st2.headView
    let hconf := (conflictFilesH st2 ++ conflictFilesLenientH st2).map (·.2) ++ ((treeConflicts (LogF.srcH st2).tree).eraseDups.filterMap
      fun f => lastPathOf (LogF.srcH st2) f)
    -- the workspace's own bytes at a path this view does not have (`keptEdits`)
    let lost := recreated ((st.changeView n).get treePath).treeOps.toList
      ((st2.headView).get treePath).treeOps.toList
    let W1 := dropView W0 inp.files (fun p => (nc.lookup p).map joinLines) lost
    let kept := keptEdits inp.files (fun p => (nc.lookup p).map joinLines) W1
    let W := W1 ++ kept
    let keptP := kept.map (·.1)
    let moved := (parseReads inp.reads).filter fun p => nc.lookup p != hc.lookup p
    if !moved.isEmpty then
      failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
    else
    let src := LogF.srcH st
    let based := ((changeOf st n).map fun c0 =>
      if c0.info.agent == wsId ws then readKeyPaths src c0.reads else []).getD []
    let ch := changedCaches nc hc
    let shown := ch.filter (· ∈ based)
    let others := ch.filter (· ∉ based)
    let hs := shown.map fun p => (p, Report.hunks ((nc.lookup p).getD []) ((hc.lookup p).getD []))
    let opn := openOfI its st (wsId ws)
    syncActs dir inp.files W ++
    refreshMark dir ((st.changeView h).get treePath).treeOps.toList (Base.change h) ++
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


/-- Retain the lazy recorded-read path and use the shared conflict report. -/
@[csimp] theorem refreshOnFIKReads_eq_shared : @refreshOnFIKReads = @refreshOnFIKShared := by
  funext its rep inp json ws o l st n h
  unfold refreshOnFIKReads refreshOnFIKShared
  simp only [readKeyPaths_eq, Thunk.get, keyPathV_eq, reportHunksV_eq, showKeyV_eq, headConflictPaths_eq]
  rfl


@[csimp] theorem refreshOnFIKM_eq_reads : @refreshOnFIKM = @refreshOnFIKReads := by
  funext its rep inp json ws o l st n h
  unfold refreshOnFIKReads
  simp only [readKeyPaths_eq]
  rfl


/-- Keep the complete substitution after the later lazy-read registration. -/
@[csimp] theorem refreshOnFIKM_eq_shared_reads : @refreshOnFIKM = @refreshOnFIKShared :=
  refreshOnFIKM_eq_reads.trans refreshOnFIKReads_eq_shared

@[csimp] theorem refreshOnFIK_eq_shared_reads : @refreshOnFIK = @refreshOnFIKShared :=
  refreshOnFIK_eq_M.trans refreshOnFIKM_eq_shared_reads


end Mochi.Impl.Agent
