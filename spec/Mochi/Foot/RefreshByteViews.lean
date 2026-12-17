import Mochi.Foot.SnapshotArrays
import Mochi.Foot.RefreshCached
import Mochi.Foot.RefreshOwnRows

/-! Keep line contents as byte arrays during whole-view comparisons. Convert
only the paths whose contents are included in a diagnostic or a safe write. -/
namespace Mochi.Foot.RefreshByteViews
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

structure View where
  tree : List Tree.Op
  lines : Nat → Option (List (Nat × ByteArray))

def View.toView (v : View) : ReplyRd.View :=
  ⟨v.tree,fun f => (v.lines f).map (List.map BA.entL)⟩

def view (R : Rd) (on : Option ChangeId) : View :=
  let get := baseGetRd R on
  ⟨(get treePath).treeOps.toList,fun f => fileLinesARd R (get (fileKey f))⟩

theorem mapM_entL (get : Nat → Option ByteArray) (xs : List Nat) :
    (xs.mapM (fun x => (get x).map fun b => (x,b))).map (List.map BA.entL) =
      xs.mapM (fun x => (get x).map fun b => (x,b.toList)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    cases hx : get x with
    | none => simp only [hx,Option.map_none,bind,Option.bind,Option.map_none]
    | some b =>
      simp only [hx,Option.map_some,bind,Option.bind]
      rw [← ih]
      cases xs.mapM (fun x => (get x).map fun b => (x,b)) <;> rfl

theorem view_eq (R : Rd) (on : Option ChangeId) : (view R on).toView = ReplyRd.view R on := by
  have hg : baseGetRd R on = (match on with | none => R.head | some i => ReplyRd.snap R i) := by
    cases on <;> rfl
  unfold view View.toView ReplyRd.view
  rw [hg]
  congr 1
  funext f
  unfold fileLinesARd ReplyRd.flat
  dsimp only
  cases FL.flatten ({ops := KeyEnv.buildMap R.op (((match on with | none => R.head | some i => ReplyRd.snap R i) (fileKey f)).asLines.ops)} : Env)
      ((match on with | none => R.head | some i => ReplyRd.snap R i) (fileKey f)).asLines with
  | none => rfl
  | some ids => exact mapM_entL R.text ids

structure Cache where
  paths : Thunk (List (Nat × List String))
  values : Thunk (Std.HashMap (List String) (Unit → Option (List ByteArray)))

def cache (v : Thunk View) : Cache :=
  let paths := Thunk.mk fun _ => match TreeK.flatten ⟨v.get.tree⟩ with
    | none => []
    | some t => liveFiles v.get.tree t
  ⟨paths,PathCache.contents paths (fun f => (v.get.lines f).map (List.map Prod.snd))⟩

def lookup (c : Cache) (p : List String) : Option (List ByteArray) := PathCache.lookup c.values p

def lookupList (c : Cache) (p : List String) : Option (List Bytes) :=
  (lookup c p).map (List.map ByteArray.toList)

theorem lookup_eq (v : Thunk View) (p : List String) :
    lookupList (cache v) p = ReplyRd.fileAt v.get.toView p := by
  simp only [lookupList,lookup,cache,PathCache.contents_eq,View.toView,ReplyRd.fileAt,Thunk.get]
  cases h : TreeK.flatten ⟨(v.fn ()).tree⟩ with
  | none => rfl
  | some t =>
    dsimp only
    cases (liveFiles (v.fn ()).tree t).find? (·.2 == p) with
    | none => rfl
    | some x =>
      simp only [Option.bind_some,Option.map_map,List.map_map,Function.comp_def,BA.entL]

theorem lookupList_eq_raw (v : Thunk View) (p : List String) :
    (lookup (cache v) p).map (List.map ByteArray.toList) = ReplyRd.fileAt v.get.toView p :=
  lookup_eq v p

def eqLines : List ByteArray → List ByteArray → Bool
  | [],[] => true
  | x::xs,y::ys => eqB x y && eqLines xs ys
  | _,_ => false

theorem eqLines_eq (xs ys : List ByteArray) :
    eqLines xs ys = (xs.map ByteArray.toList == ys.map ByteArray.toList) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      apply Bool.eq_iff_iff.mpr
      simp only [eqLines,Bool.and_eq_true,eqB_iff,ih,beq_iff_eq,List.map_cons,List.cons.injEq]

def eqOptions : Option (List ByteArray) → Option (List ByteArray) → Bool
  | none,none => true
  | some xs,some ys => eqLines xs ys
  | _,_ => false

theorem eqOptions_eq (xs ys : Option (List ByteArray)) :
    eqOptions xs ys = (xs.map (List.map ByteArray.toList) == ys.map (List.map ByteArray.toList)) := by
  cases xs <;> cases ys <;> simp only [eqOptions,Option.map_none,Option.map_some]
  all_goals try rfl
  exact eqLines_eq _ _

def paths (c : Cache) : List (List String) :=
  (c.paths.get.filter fun (_,p) => !p.contains ".mochi").map Prod.snd

theorem paths_eq (v : Thunk View) : paths (cache v) = RefreshRd.paths v.get.toView := by
  simp only [paths,cache,RefreshRd.paths,View.toView,Thunk.get]
  cases TreeK.flatten ⟨(v.fn ()).tree⟩ <;> rfl

def changed (u v : Cache) : List (List String) :=
  ((paths u ++ paths v).eraseDups).filter fun p => !eqOptions (lookup u p) (lookup v p)

theorem changed_eq (u v : Thunk View) : changed (cache u) (cache v) =
    RefreshRd.changedPaths u.get.toView v.get.toView := by
  simp only [changed,paths_eq,eqOptions_eq,lookupList_eq_raw,lookup_eq,RefreshRd.changedPaths,bne]

def readResult (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (R A : Rd) (n h : ChangeId)
    (c : Change Mochi.Impl.R) (r : Report) : List Action :=
  let nc := cache (Thunk.mk fun _ => view R (some n))
  let hc := cache (Thunk.mk fun _ => view R (some h))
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
  let ch := changed nc hc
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


theorem readResult_eq (rows inp files json ws R A n h c r) :
    readResult rows inp files json ws R A n h c r =
      RefreshRd.readResult rows inp files json ws R A n h c r := by
  rw [RefreshRd.readResult_eq_M]
  unfold readResult RefreshRd.readResultM
  simp only [eqOptions_eq,lookupList_eq_raw,lookup_eq,changed_eq,view_eq,Thunk.get,
    ReplyRd.lazyCache_lookup,RefreshRd.changedLazyCaches_eq,bne]

def result (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (R A : Rd) (n h cid : ChangeId) (o : CObj) : List Action :=
  match ReportFlagsThin.report A cid with
  | .error e => failA json e
  | .ok r =>
    let c := if r.conflicts.isEmpty then Thin.expandT o
      else (ReportRd.change A cid).getD (Thin.expandT o)
    readResult rows inp files json ws R A n h c r

theorem result_eq (rows inp files json ws R A n h cid o) :
    result rows inp files json ws R A n h cid o =
      RefreshReportDeferred.result rows inp files json ws R A n h cid o := by
  simp only [result,RefreshReportDeferred.result,readResult_eq]
  rfl

theorem snapshot_arrays_eq (R : Rd) (W : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) :
    SnapshotArrays.snapshot none R {} W on ag it rd = snapshotObjRd R W on ag it rd := by
  rw [SnapshotArrays.snapshot_eq]
  simp only [PatchFlatLand.snapshot,PatchFlatLand.fileLines,fileLinesTab,
    UntouchedRd.snapshot,snapshotObjRd,snapshotWithRd,UntouchedRd.patchedGet,
    Std.HashMap.isEmpty_empty,ite_true]
  rfl

def singleClean (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n h : ChangeId) : Option (List Action) :=
  if !R.main.contains n then none else
  if !wfB (mkWorkspaceB files).paths then none else
  let o := SnapshotArrays.snapshot none R {} (mkWorkspaceB files) (some n) (wsId ws) "refresh" []
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewRd.result R o
  some (result rows inp files json ws R A n h o.id o)

theorem singleClean_eq (R rows inp files json ws n h) :
    singleClean R rows inp files json ws n h = RefreshRd.singleClean R rows inp files json ws n h := by
  simp only [singleClean,snapshot_arrays_eq,result_eq,RefreshReportDeferred.singleClean,← RefreshReportDeferred.singleClean_eq]

def singleAny (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n h : ChangeId) : Option (List Action) :=
  let us := undecidedRd R (some n) []
  let uh := undecidedRd R (some h) []
  if !us.isEmpty || !uh.isEmpty then some (RefreshRd.readConflicted R inp files json ws n h us uh)
  else singleClean R rows inp files json ws n h

theorem singleAny_eq (R rows inp files json ws n h) :
    singleAny R rows inp files json ws n h = RefreshRd.singleAny R rows inp files json ws n h := by
  simp only [singleAny,singleClean_eq,RefreshRd.singleAny]

def routeAll (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (j : Bool) (ws : String) (n : Nat) : Option Plan :=
  match frontierRd R with
  | [h] => (singleAny R rows inp files j ws n h).map (RefreshRd.readPlan R inp files ws n h)
  | _ =>
    let obj := PreviewRd.mergeObj R (wsId ws) "merge heads"
    if R.hasObj (objHash (cobjC.enc obj)) then none else
    let A := PreviewRd.result R obj
    (singleAny A rows inp files j ws n obj.id).map fun ys =>
      RefreshRd.readPlan A inp files ws n obj.id (mergeThen j (PreviewRd.landActions obj none) ys)

theorem routeAll_eq (R rows inp files j ws n) :
    routeAll R rows inp files j ws n = RefreshRd.routeAll R rows inp files j ws n := by
  simp only [routeAll,RefreshRd.routeAll,singleAny_eq]
  rfl

def tryPlan (R : Rd) (rows : List (ChangeId × List Flag)) (now : Nat)
    (ws : String) (json : Bool) (inp : InputB) : Option Plan :=
  if (splitPath (wsDir ws)).contains ".mochi" then none else
  match Base.parse inp.base.toList with
  | some (.change n) =>
    if !R.main.contains n then none else
    routeAll R rows {PreviewRd.replyInput inp with now} inp.files json ws n
  | _ => none

theorem tryPlan_eq (R rows now ws json inp) :
    tryPlan R rows now ws json inp = RefreshRd.tryPlan R rows now ws json inp := by
  simp only [tryPlan,RefreshRd.tryPlan,routeAll_eq]
  rfl

def rrPlan (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (R : Rd) (req : ReqB) : Option Plan :=
  match rows,req with
  | some rs,.agent (.refresh ws j) inp =>
    if prov && cachedGate cache R then tryPlan R rs now ws j inp else none
  | _,_ => none

theorem rrPlan_eq (cache prov rows now R req) :
    rrPlan cache prov rows now R req = rrPlanCached cache prov rows now R req := by
  simp only [rrPlan,rrPlanCached,tryPlan_eq]
  rfl

def plan (cache : KeyCache) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (R : Rd) (req : ReqB) (S : SnapB) : Plan :=
  match req with
  | .agent cmd inp =>
    match RefreshRd.early R cmd inp.base.toList with
    | some acts => actionsPlan acts
    | none =>
      match rrPlan cache prov rows now R req with
      | some p => p
      | none =>
        match rrActionsCached cache prov rows now R req with
        | some acts => actionsPlan acts
        | none => reloadPlanHash prov rows now req S
  | _ => reloadPlanHash prov rows now req S

theorem plan_eq (cache prov rows now R req S) :
    plan cache prov rows now R req S = planRRFCached cache replyF prov rows now R req S := by
  simp only [plan,planRRFCached,rrPlan_eq]
  rfl

#print axioms plan_eq

#print axioms view_eq
#print axioms lookup_eq
#print axioms eqOptions_eq
#print axioms changed_eq
#print axioms readResult_eq
end Mochi.Foot.RefreshByteViews
