import Mochi.Impl.Agent.FastReport
namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- `agentOf (storeOf st)` from the one change (`agentOfC_eq`). -/
def agentOfC (st : FState) (i : ChangeId) : String := ((changeOf st i).map (·.info.agent)).getD ""

theorem agentOfC_eq (st : FState) (i : ChangeId) : agentOfC st i = agentOf (storeOf st) i := by
  simp only [agentOfC, agentOf, changeOf_eq]

/-- `changeLabel (storeOf st)` from the one change. -/
def changeLabelC (st : FState) (i : ChangeId) : String :=
  match changeOf st i with
  | some c => s!"change {i} (by {c.info.agent}{if c.info.intent.isEmpty then "" else ": " ++ c.info.intent})"
  | none => s!"change {i}"

theorem changeLabelC_eq (st : FState) (i : ChangeId) : changeLabelC st i = changeLabel (storeOf st) i := by
  simp only [changeLabelC, changeLabel, changeOf_eq]; rfl

/-- The report after the landing actions `sa`, from the state they extend
(`rep`, `reportDataOn` or the hot one), reloading only when they do not just append. -/
def reportAfter (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (o l : Bytes) (st : FState) (sa : List Action) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  match afterOn st sa with
  | some (.ok st2) => rep st2 cid
  | some (.error e) => .error e
  | none =>
    let d2 := (⟨o, l⟩ : Disk).performAll sa
    reportData d2.objs d2.log cid

theorem reportAfter_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st)
    (rep : FState → ChangeId → Except String (FState × Change R × Report)) (sa : List Action) (cid : ChangeId)
    (hrep : ∀ st2, FState.load ((⟨o, l⟩ : Disk).performAll sa).objs ((⟨o, l⟩ : Disk).performAll sa).log = .ok st2 →
      rep st2 cid = reportDataOn st2 cid) :
    reportAfter rep o l st sa cid =
      reportData ((⟨o, l⟩ : Disk).performAll sa).objs ((⟨o, l⟩ : Disk).performAll sa).log cid := by
  unfold reportAfter
  cases ha : afterOn st sa with
  | none => rfl
  | some r =>
    have hl := afterOn_load h ha
    cases r with
    | ok st2 => simp only [reportData, hl, hrep st2 hl]
    | error e => simp only [reportData, hl]

/-- `refreshOn` without reloading the store: the landing store planned on the
loaded state (`landStoreOn`), the report from the state it extends
(`reportAfter`), the base change and agents from `changeOf`. -/
def refreshOnF (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (n h : ChangeId) :
    List Action :=
  let dir := wsDir ws
  let cid := st.nextChange
  let us := undecided st (some n) []
  let uh := undecided st (some h) []
  if !us.isEmpty || !uh.isEmpty then
    conflictedOn st inp json ws n h us uh
  else
  let sa := landStoreOn o l st inp.files dir (wsId ws) "refresh" [] (some n) cid
  if !snapAppends (sa.take 3) then failA json (errText sa) else
  match reportAfter rep o l st sa cid with
  | .error e => failA json e
  | .ok (st2, c, r) =>
    if !r.conflicts.isEmpty then
      let src2 := srcOfF st2
      let (_, sds) := reportHunks st2 src2 c r
      let cs := r.conflicts.map (showKey src2)
      (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
          ("error", .str Mochi.Impl.Agent.refreshConflictAdvice),
          ("conflicts", .arr (cs.map .str)),
          ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
            ("workspace", .str (agentOfC st2 i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
       else [.err s!"refresh refused: {Mochi.Impl.Agent.refreshConflictAdvice}. Conflicting paths: {", ".intercalate cs}\n"] ++
        sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabelC st2 i}'s side\n{d}\n") ++
      [.exit exitFlagged]
    else
    -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
    -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
    let W0 := viewFilesAny st2 st2.headView
    let hconf := (conflictFiles st2 ++ conflictFilesLenient st2).map (·.2) ++ ((treeConflicts (srcOfF st2).tree).eraseDups.filterMap
      fun f => lastPathOf (srcOfF st2) f)
    let oldV := st.changeView n
    let newV := st.changeView h
    -- the workspace's own bytes at a path this view does not have (`keptEdits`)
    let lost := recreated ((st.changeView n).get treePath).treeOps.toList
      ((st2.headView).get treePath).treeOps.toList
    let W1 := dropView W0 inp.files (fun p => (fileAt oldV p).map joinLines) lost
    let kept := keptEdits inp.files (fun p => (fileAt oldV p).map joinLines) W1
    let W := W1 ++ kept
    let keptP := kept.map (·.1)
    let moved := (parseReads inp.reads).filter fun p => fileAt oldV p != fileAt newV p
    if !moved.isEmpty then
      failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed. {Mochi.Impl.Agent.refreshReadAdvice}"
    else
    let src := srcOfF st
    let based := ((changeOf st n).map fun c0 =>
      if c0.info.agent == wsId ws then c0.reads.filterMap (keyPath src) else []).getD []
    let ch := changedPaths oldV newV
    let shown := ch.filter (· ∈ based)
    let others := ch.filter (· ∉ based)
    let hs := shown.map fun p => (p, Report.hunks ((fileAt oldV p).getD []) ((fileAt newV p).getD []))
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
        [say s!"kept: your edits to {", ".intercalate (keptP.map pathStr)} are in no file on main: another landing removed or re-created it without them, so they are still in your workspace and not on your new base. {Mochi.Impl.Agent.refreshKeptAdvice}\n"]) ++
      (if opn.isEmpty then [] else
        [say s!"next: run your tests here, then mochi resolve {" ".intercalate opn} --workspace {wsId ws}\n"])) ++
    [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]

/-- The same plan with one shared path/content cache per view. -/
def refreshOnFM (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (n h : ChangeId) :
    List Action :=
  let nc := fileCache (st.changeView n)
  let hc := fileCache (st.changeView h)
  let dir := wsDir ws
  let cid := st.nextChange
  let us := undecided st (some n) []
  let uh := undecided st (some h) []
  if !us.isEmpty || !uh.isEmpty then
    conflictedOn st inp json ws n h us uh
  else
  let sa := landStoreOn o l st inp.files dir (wsId ws) "refresh" [] (some n) cid
  if !snapAppends (sa.take 3) then failA json (errText sa) else
  match reportAfter rep o l st sa cid with
  | .error e => failA json e
  | .ok (st2, c, r) =>
    if !r.conflicts.isEmpty then
      let src2 := srcOfF st2
      let (_, sds) := reportHunks st2 src2 c r
      let cs := r.conflicts.map (showKey src2)
      (if json then [outJ (.obj [("ok", .bool false), ("workspace", .str (wsId ws)),
          ("error", .str Mochi.Impl.Agent.refreshConflictAdvice),
          ("conflicts", .arr (cs.map .str)),
          ("sides", .arr (sds.map fun (p, i, d) => .obj [("path", .str (pathStr p)), ("change", .num i),
            ("workspace", .str (agentOfC st2 i)), ("diff", .str d)])), ("exit", .num exitFlagged)])]
       else [.err s!"refresh refused: {Mochi.Impl.Agent.refreshConflictAdvice}. Conflicting paths: {", ".intercalate cs}\n"] ++
        sds.map fun (p, i, d) => say s!"--- {pathStr p}: conflict, your side -> {changeLabelC st2 i}'s side\n{d}\n") ++
      [.exit exitFlagged]
    else
    -- `main` may be conflicted (a file, or the tree): the workspace gets `viewFilesAny`
    -- (a conflicted file as its first side, a second entry at one path as NAME~F<inode>)
    let W0 := viewFilesAny st2 st2.headView
    let hconf := (conflictFiles st2 ++ conflictFilesLenient st2).map (·.2) ++ ((treeConflicts (srcOfF st2).tree).eraseDups.filterMap
      fun f => lastPathOf (srcOfF st2) f)
    -- the workspace's own bytes at a path this view does not have (`keptEdits`)
    let lost := recreated ((st.changeView n).get treePath).treeOps.toList
      ((st2.headView).get treePath).treeOps.toList
    let W1 := dropView W0 inp.files (fun p => (nc.lookup p).map joinLines) lost
    let kept := keptEdits inp.files (fun p => (nc.lookup p).map joinLines) W1
    let W := W1 ++ kept
    let keptP := kept.map (·.1)
    let moved := (parseReads inp.reads).filter fun p => nc.lookup p != hc.lookup p
    if !moved.isEmpty then
      failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed. {Mochi.Impl.Agent.refreshReadAdvice}"
    else
    let src := srcOfF st
    let based := ((changeOf st n).map fun c0 =>
      if c0.info.agent == wsId ws then c0.reads.filterMap (keyPath src) else []).getD []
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
        [say s!"kept: your edits to {", ".intercalate (keptP.map pathStr)} are in no file on main: another landing removed or re-created it without them, so they are still in your workspace and not on your new base. {Mochi.Impl.Agent.refreshKeptAdvice}\n"]) ++
      (if opn.isEmpty then [] else
        [say s!"next: run your tests here, then mochi resolve {" ".intercalate opn} --workspace {wsId ws}\n"])) ++
    [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]

@[csimp] theorem refreshOnF_eq_M : @refreshOnF = @refreshOnFM := by
  funext rep inp json ws o l st n h
  unfold refreshOnFM
  simp only [fileCache_lookup, changedCaches_eq] <;> rfl


def refreshActsOn (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some (.head _) => failA json "refresh needs a workspace based on a landed change; make a new workspace"
  | some (.change n) =>
    if !st.mainSet.contains n then failA json s!"change {n} has not landed" else
    match st.frontier with
    | [h] => refreshOnF rep inp json ws o l st n h
    | _ => failA json "expected one checked root"

theorem refreshOnF_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st)
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (n hd : ChangeId)
    (hrep : ∀ st2, FState.load ((⟨o, l⟩ : Disk).performAll
        (landStore o l inp.files (wsDir ws) (wsId ws) "refresh" [] (some n) st.nextChange)).objs
        ((⟨o, l⟩ : Disk).performAll
        (landStore o l inp.files (wsDir ws) (wsId ws) "refresh" [] (some n) st.nextChange)).log = .ok st2 →
      rep st2 st.nextChange = reportDataOn st2 st.nextChange) :
    refreshOnF rep inp json ws o l st n hd = refreshOn inp json ws o l st n hd := by
  unfold refreshOnF refreshOn
  simp only [landStoreOn_eq h, reportAfter_eq h rep _ _ hrep, agentOfC_eq, changeLabelC_eq, changeOf_eq]
  rfl

theorem refreshActsOn_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st)
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (P : Disk → Prop) (hP : P ⟨o, l⟩)
    (hrep : ∀ o' l' st', P ⟨o', l'⟩ → FState.load o' l' = .ok st' → ∀ files dir ag n st2,
      FState.load ((⟨o', l'⟩ : Disk).performAll (landStore o' l' files dir ag "refresh" [] (some n) st'.nextChange)).objs
        ((⟨o', l'⟩ : Disk).performAll (landStore o' l' files dir ag "refresh" [] (some n) st'.nextChange)).log = .ok st2 →
      rep st2 st'.nextChange = reportDataOn st2 st'.nextChange)
    (inp : Input) (json : Bool) (ws : String) :
    refreshActsOn rep inp json ws o l st = refreshActs inp json ws o l st := by
  have e1 : ∀ n hd, refreshOnF rep inp json ws o l st n hd = refreshOn inp json ws o l st n hd :=
    fun n hd => refreshOnF_eq h rep inp json ws n hd (hrep o l st hP h _ _ _ _)
  unfold refreshActsOn refreshActs
  simp only [e1]
  rfl

/-- With the history's report: no hypothesis beyond the load. -/
theorem refreshActsOn_hist {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (inp : Input) (json : Bool)
    (ws : String) : refreshActsOn reportDataOn inp json ws o l st = refreshActs inp json ws o l st :=
  refreshActsOn_eq h reportDataOn (fun _ => True) trivial
    (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) inp json ws

end Mochi.Impl.Agent
