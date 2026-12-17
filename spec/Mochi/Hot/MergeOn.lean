import Mochi.Impl.Agent.FastReport

/-!
# C27-P2: merge-heads on the loaded state

With several heads on `main`, `workspace new --base head` (`headWorkspace`) and
`refresh` (`refreshActs`) land a merge change first: `Fast.run (.mergeHeads ..) o l`
loads the whole store from its bytes, then `FState.load` loads the result again.
`mergeHeadsOn` plans the merge on the loaded state (as `mergeOn` does a
landing's), and `afterOn` extends the state by the appended records instead of
reloading. Each new function is equal to the one it replaces whenever `st` is
the load of `o`/`l` (no other hypothesis).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- `Fast.run (.mergeHeads ag it)` on the loaded state. -/
def mergeHeadsOn (st : FState) (ag it : String) : List Action :=
  match st.doMergeHeads ag it with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

theorem run_mergeHeads_on {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (ag it : String) :
    Fast.run (.mergeHeads ag it) o l [] = mergeHeadsOn st ag it := by
  simp only [Fast.run, h, mergeHeadsOn]; rfl

/-- `headWorkspace` without reloading the store. -/
def headWorkspaceOn (inp : Input) (json : Bool) (n : String) (o l : Bytes) (st : FState) : List Action :=
  match st.frontier with
  | [f] => checkoutActs inp.now json n st (st.changeView f) (wsDir n) (.change f)
  | _ =>
    let cid := st.nextChange
    let a1 := mergeHeadsOn st n "merge heads"
    if !snapAppends a1 then failA json (errText a1) else
    match afterOn st a1 with
    | some (.ok st1) => mergeThen json a1 (checkoutActs inp.now json n st1 (st1.changeView cid) (wsDir n) (.change cid))
    | some (.error e) => failA json e
    | none =>
      let d1 := (⟨o, l⟩ : Disk).performAll a1
      match FState.load d1.objs d1.log with
      | .error e => failA json e
      | .ok st1 => mergeThen json a1 (checkoutActs inp.now json n st1 (st1.changeView cid) (wsDir n) (.change cid))

theorem headWorkspaceOn_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (inp : Input) (json : Bool)
    (n : String) : headWorkspaceOn inp json n o l st = headWorkspace inp json n o l st := by
  unfold headWorkspaceOn headWorkspace
  rw [run_mergeHeads_on h]
  have rest : ∀ (fr : List ChangeId), (∀ f, fr ≠ [f]) →
      (match fr with
        | [f] => checkoutActs inp.now json n st (st.changeView f) (wsDir n) (.change f)
        | _ =>
          let cid := st.nextChange
          let a1 := mergeHeadsOn st n "merge heads"
          if !snapAppends a1 then failA json (errText a1) else
          match afterOn st a1 with
          | some (.ok st1) => mergeThen json a1 (checkoutActs inp.now json n st1 (st1.changeView cid) (wsDir n) (.change cid))
          | some (.error e) => failA json e
          | none =>
            let d1 := (⟨o, l⟩ : Disk).performAll a1
            match FState.load d1.objs d1.log with
            | .error e => failA json e
            | .ok st1 => mergeThen json a1 (checkoutActs inp.now json n st1 (st1.changeView cid) (wsDir n) (.change cid))) =
      (match fr with
        | [f] => checkoutActs inp.now json n st (st.changeView f) (wsDir n) (.change f)
        | _ =>
          let cid := st.nextChange
          let a1 := mergeHeadsOn st n "merge heads"
          if !snapAppends a1 then failA json (errText a1) else
          let d1 := (⟨o, l⟩ : Disk).performAll a1
          match FState.load d1.objs d1.log with
          | .error e => failA json e
          | .ok st1 => mergeThen json a1 (checkoutActs inp.now json n st1 (st1.changeView cid) (wsDir n) (.change cid))) := by
    intro fr hfr
    split
    · rename_i f; exact absurd rfl (hfr f)
    · dsimp only
      split
      · rfl
      · cases ha : afterOn st (mergeHeadsOn st n "merge heads") with
        | none => rfl
        | some r =>
          have hl := afterOn_load h ha
          cases r with
          | ok st1 => simp only [hl]
          | error e => simp only [hl]
  cases hfr : st.frontier with
  | nil => exact rest [] (fun f h => by cases h)
  | cons f t =>
    cases t with
    | nil => rfl
    | cons g t' => exact rest (f :: g :: t') (fun x h => by cases h)

/-- **`headView` without reloading the store** (C27-R-view-plan-cost). `headView` was written
as `headWorkspace` was before C27 -- the merge run on the store's BYTES and the result loaded
with `FState.load` -- so every `--base head --view` on a main with several heads, which is
production's normal state, replayed the whole store in the planning child. On production that
child hit its memory cap and the parent replanned (4 concurrent views, ~6.5 s of replan each,
7.5 GB peak, `replanned=1`), while `workspace new --base head` on the same heads planned in one
go, because `headWorkspaceOn` has taken the merge from the LOADED state since C27. This is
that same shape for the view: `mergeHeadsOn st` and `afterOn st`, with the reload kept only
as the fallback `afterOn` cannot answer. The merge is still never committed -- there is no
`mergeThen`, which is exactly what makes it a view. -/
def headViewOn (inp : Input) (json : Bool) (n : String) (o l : Bytes) (st : FState) : List Action :=
  match st.frontier with
  | [f] => checkoutMark inp.now json n st (st.changeView f) (wsDir n) (viewMarker [f])
  | _ =>
    let cid := st.nextChange
    let a1 := mergeHeadsOn st n "merge heads"
    if !snapAppends a1 then failA json (errText a1) else
    match afterOn st a1 with
    | some (.ok st1) => checkoutMark inp.now json n st1 (st1.changeView cid) (wsDir n) (viewMarker st.frontier)
    | some (.error e) => failA json e
    | none =>
      let d1 := (⟨o, l⟩ : Disk).performAll a1
      match FState.load d1.objs d1.log with
      | .error e => failA json e
      | .ok st1 => checkoutMark inp.now json n st1 (st1.changeView cid) (wsDir n) (viewMarker st.frontier)

theorem headViewOn_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (inp : Input)
    (json : Bool) (n : String) : headViewOn inp json n o l st = headView inp json n o l st := by
  unfold headViewOn headView
  rw [show mergeBatch n o l = mergeHeadsOn st n "merge heads" from run_mergeHeads_on h n "merge heads"]
  have rest : ∀ (fr : List ChangeId), (∀ f, fr ≠ [f]) →
      (match fr with
        | [f] => checkoutMark inp.now json n st (st.changeView f) (wsDir n) (viewMarker [f])
        | _ =>
          let cid := st.nextChange
          let a1 := mergeHeadsOn st n "merge heads"
          if !snapAppends a1 then failA json (errText a1) else
          match afterOn st a1 with
          | some (.ok st1) => checkoutMark inp.now json n st1 (st1.changeView cid) (wsDir n) (viewMarker fr)
          | some (.error e) => failA json e
          | none =>
            let d1 := (⟨o, l⟩ : Disk).performAll a1
            match FState.load d1.objs d1.log with
            | .error e => failA json e
            | .ok st1 => checkoutMark inp.now json n st1 (st1.changeView cid) (wsDir n) (viewMarker fr)) =
      (match fr with
        | [f] => checkoutMark inp.now json n st (st.changeView f) (wsDir n) (viewMarker [f])
        | _ =>
          let cid := st.nextChange
          let a1 := mergeHeadsOn st n "merge heads"
          if !snapAppends a1 then failA json (errText a1) else
          match mergedState o l a1 with
          | .error e => failA json e
          | .ok st1 => checkoutMark inp.now json n st1 (st1.changeView cid) (wsDir n) (viewMarker fr)) := by
    intro fr hfr
    split
    · rename_i f; exact absurd rfl (hfr f)
    · dsimp only
      split
      · rfl
      · cases ha : afterOn st (mergeHeadsOn st n "merge heads") with
        | none => rfl
        | some r =>
          have hl := afterOn_load h ha
          cases r with
          | ok st1 => simp only [mergedState, hl]
          | error e => simp only [mergedState, hl]
  cases hfr : st.frontier with
  | nil => exact rest [] (fun f h => by cases h)
  | cons f t =>
    cases t with
    | nil => rfl
    | cons g t' => exact rest (f :: g :: t') (fun x h => by cases h)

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
    else if !((parseReads inp.reads).filter fun p => fileAt (st.changeView n) p != fileAt (st.changeView h) p).isEmpty then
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
      failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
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
        [say s!"kept: your edits to {", ".intercalate (keptP.map pathStr)} are in no file on main: another landing removed or re-created it without them, so they are still in your workspace and not on your new base; land them (mochi land) to open them as conflict items, or delete the file if main's removal is right\n"]) ++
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
      failA json s!"refresh refused: since your last landing you read {", ".intercalate (moved.map pathStr)}, which main has changed; land first (mochi land), then refresh"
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
        [say s!"kept: your edits to {", ".intercalate (keptP.map pathStr)} are in no file on main: another landing removed or re-created it without them, so they are still in your workspace and not on your new base; land them (mochi land) to open them as conflict items, or delete the file if main's removal is right\n"]) ++
      (if opn.isEmpty then [] else
        [say s!"next: run your tests here, then mochi resolve {" ".intercalate opn} --workspace {wsId ws}\n"])) ++
    [event inp.now "refresh" [("workspace", .str (wsId ws)), ("from", .num n), ("base", .num h)], .exit exitOk]

@[csimp] theorem refreshOnF_eq_M : @refreshOnF = @refreshOnFM := by
  funext rep inp json ws o l st n h
  unfold refreshOnFM
  simp only [fileCache_lookup, changedCaches_eq] <;> rfl


/-- `refresh` with several heads: merge them on the loaded state, extend it, refresh onto the merge. -/
def refreshMergeOn (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (n : ChangeId) : List Action :=
  let a1 := mergeHeadsOn st (wsId ws) "merge heads"
  if !snapAppends a1 then failA json (errText a1) else
  let d1 := (⟨o, l⟩ : Disk).performAll a1
  match afterOn st a1 with
  | some (.ok st1) =>
    mergeThen json a1 (refreshOnF rep inp json ws d1.objs d1.log st1 n (st1.nextChange - 1))
  | some (.error e) => failA json e
  | none =>
    match FState.load d1.objs d1.log with
    | .error e => failA json e
    | .ok st1 =>
      mergeThen json a1 (refreshOnF rep inp json ws d1.objs d1.log st1 n (st1.nextChange - 1))

/-- `refreshActs` without reloading the store. -/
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
    | _ =>
      refreshMergeOn rep inp json ws o l st n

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

theorem refreshMergeOn_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st)
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (P : Disk → Prop) (hP : P ⟨o, l⟩)
    (hPm : ∀ (o' l' : Bytes) ag it, P ⟨o', l'⟩ → P ((⟨o', l'⟩ : Disk).performAll (Fast.run (.mergeHeads ag it) o' l' [])))
    (hrep : ∀ o' l' st', P ⟨o', l'⟩ → FState.load o' l' = .ok st' → ∀ files dir ag n st2,
      FState.load ((⟨o', l'⟩ : Disk).performAll (landStore o' l' files dir ag "refresh" [] (some n) st'.nextChange)).objs
        ((⟨o', l'⟩ : Disk).performAll (landStore o' l' files dir ag "refresh" [] (some n) st'.nextChange)).log = .ok st2 →
      rep st2 st'.nextChange = reportDataOn st2 st'.nextChange)
    (inp : Input) (json : Bool) (ws : String) (n : ChangeId) :
    refreshMergeOn rep inp json ws o l st n =
      (let a1 := Fast.run (.mergeHeads (wsId ws) "merge heads") o l []
      if !snapAppends a1 then failA json (errText a1) else
      let d1 := (⟨o, l⟩ : Disk).performAll a1
      match FState.load d1.objs d1.log with
      | .error e => failA json e
      | .ok st1 =>
        mergeThen json a1 (refreshOn inp json ws d1.objs d1.log st1 n (st1.nextChange - 1))) := by
  have hP1 : P ((⟨o, l⟩ : Disk).performAll (mergeHeadsOn st (wsId ws) "merge heads")) := by
    have := hPm o l (wsId ws) "merge heads" hP; rwa [run_mergeHeads_on h] at this
  unfold refreshMergeOn
  rw [run_mergeHeads_on h]
  dsimp only
  split
  · rfl
  · cases ha : afterOn st (mergeHeadsOn st (wsId ws) "merge heads") with
    | none =>
      dsimp only
      split
      · rfl
      · next st1 hl1 => rw [refreshOnF_eq hl1 rep inp json ws _ _ (hrep _ _ st1 hP1 hl1 _ _ _ _)]
    | some r =>
      have hl := afterOn_load h ha
      cases r with
      | ok st1 =>
        simp only [hl]
        rw [refreshOnF_eq hl rep inp json ws _ _ (hrep _ _ st1 hP1 hl _ _ _ _)]
      | error e => simp only [hl]

theorem refreshActsOn_eq {o l : Bytes} {st : FState} (h : FState.load o l = .ok st)
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (P : Disk → Prop) (hP : P ⟨o, l⟩)
    (hPm : ∀ (o' l' : Bytes) ag it, P ⟨o', l'⟩ → P ((⟨o', l'⟩ : Disk).performAll (Fast.run (.mergeHeads ag it) o' l' [])))
    (hrep : ∀ o' l' st', P ⟨o', l'⟩ → FState.load o' l' = .ok st' → ∀ files dir ag n st2,
      FState.load ((⟨o', l'⟩ : Disk).performAll (landStore o' l' files dir ag "refresh" [] (some n) st'.nextChange)).objs
        ((⟨o', l'⟩ : Disk).performAll (landStore o' l' files dir ag "refresh" [] (some n) st'.nextChange)).log = .ok st2 →
      rep st2 st'.nextChange = reportDataOn st2 st'.nextChange)
    (inp : Input) (json : Bool) (ws : String) :
    refreshActsOn rep inp json ws o l st = refreshActs inp json ws o l st := by
  have e1 : ∀ n hd, refreshOnF rep inp json ws o l st n hd = refreshOn inp json ws o l st n hd :=
    fun n hd => refreshOnF_eq h rep inp json ws n hd (hrep o l st hP h _ _ _ _)
  have e2 : ∀ n, refreshMergeOn rep inp json ws o l st n = _ := fun n => refreshMergeOn_eq h rep P hP hPm hrep inp json ws n
  unfold refreshActsOn refreshActs
  simp only [e1, e2]
  rfl

/-- With the history's report: no hypothesis beyond the load. -/
theorem refreshActsOn_hist {o l : Bytes} {st : FState} (h : FState.load o l = .ok st) (inp : Input) (json : Bool)
    (ws : String) : refreshActsOn reportDataOn inp json ws o l st = refreshActs inp json ws o l st :=
  refreshActsOn_eq h reportDataOn (fun _ => True) trivial (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) inp json ws

end Mochi.Impl.Agent
