import Mochi.Foot.RefreshFast
namespace Mochi.Foot.RefreshRd
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge Mochi.Forge.Json

def eqFiles : WorkspaceB → WorkspaceB → Bool
  | [], [] => true
  | (p,a)::xs, (q,b)::ys => p == q && eqB a b && eqFiles xs ys
  | _, _ => false

theorem eqFiles_eq (xs ys : WorkspaceB) : eqFiles xs ys = (xs.toW == ys.toW) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨p,a⟩ := x
      obtain ⟨q,b⟩ := y
      apply Bool.eq_iff_iff.2
      simp [eqFiles, WorkspaceB.toW, eqB_iff, ih, and_assoc]

def sideWritesRd (R : Rd) (h : Nat) (dir : String) (fs : List (Nat × List String)) : List Action :=
  (fs.filter fun (f,_) => (fileLinesARd R (baseGetRd R (some h) (fileKey f))).isNone).flatMap fun (f,p) =>
    (ReplyRd.sidesW R f).flatMap fun (i,b) =>
      [mkParent dir (".mochi" :: "conflicts" :: p),
       safeWrite (underDir dir (".mochi" :: "conflicts" :: p.dropLast ++ [s!"{p.getLast?.getD ""}.{i}"])) b]

theorem sideWritesRd_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (h : Nat) (dir : String) (fs : List (Nat × List String)) :
    sideWritesRd R h dir fs = sideWrites st (st.changeView h) dir fs := by
  have hn (f : Nat) : (fileLinesARd R (baseGetRd R (some h) (fileKey f))).isNone =
      ((st.changeView h).fileLines f).isNone := by
    rw [baseGetRd_eq hR I]
    rw [fileLinesARd_eq hR (st.changeView h) rfl rfl f, fileLines_A]
    simp only [Option.isNone_map]
  have hs (f : Nat) : ReplyRd.sidesW R f = Agent.sides st f := by
    rw [ReplyRd.sidesW_eq hR, ReplyRd.sidesScan_eq, ReplyRd.sides_eq hR I]
  simp only [sideWritesRd, sideWrites, hn, hs]

theorem toW_filterPath (files : WorkspaceB) :
    WorkspaceB.toW (files.filter fun x => !x.1.contains ".mochi") = files.toW.filter (fun x => !x.1.contains ".mochi") := by
  simp only [WorkspaceB.toW, List.filter_map, Function.comp_def]

def readConflicted (R : Rd) (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (n h : Nat) (us uh : List (Nat × List String)) : List Action :=
  let dir := wsDir ws
  let mine := mkWorkspaceB (files.filter fun (p,_) => !p.contains ".mochi")
  if !eqFiles mine (viewFilesAnyB R (some n)) then
    if us.isEmpty then refuseOpen json (wsId ws) uh else
    failA json (s!"refresh refused: your base (change {n}) has conflicts (" ++
      ", ".intercalate (us.map fun (f,p) => s!"F{f} {pathStr p}") ++
      ") and your workspace has edits on it. Resolve them (write what all sides meant, then mochi resolve F<n> ... --workspace " ++
      wsId ws ++ "), or make a workspace on main (mochi workspace new NAME --base head) and copy your edits into it")
  else if !(moved R n h inp.reads).isEmpty then
    failA json "refresh refused: since your last landing you read files main has changed; make a workspace on main"
  else
    syncActsB dir files (viewFilesAnyB R (some h)) ++
    refreshMark dir ((baseGetRd R (some h)) treePath).treeOps.toList (Base.change h) ++
    (if json then [outJ (.obj [("ok",.bool true),("workspace",.str (wsId ws)),("from",.num n),
      ("base",.num h),("conflicted",.arr (uh.map fun (_,p) => .str (pathStr p))),("exit",.num exitOk)])]
     else [say s!"workspace {wsId ws} moved from change {n} to change {h} (it had no edits)\n"] ++
       uh.map fun (_,p) => say s!"conflicted on main: {pathStr p} (mochi conflicts)\n") ++
    [event inp.now "refresh" [("workspace",.str (wsId ws)),("from",.num n),("base",.num h)],.exit exitOk]

def stateConflicted (st : FState) (inp : Input) (json : Bool) (ws : String)
    (n h : Nat) (us uh : List (Nat × List String)) : List Action :=
  let dir := wsDir ws
  let mine := mkWorkspace (inp.files.filter fun (p,_) => !p.contains ".mochi")
  if mine != Agent.viewFilesAny st (st.changeView n) then
    if us.isEmpty then refuseOpen json (wsId ws) uh else
    failA json (s!"refresh refused: your base (change {n}) has conflicts (" ++
      ", ".intercalate (us.map fun (f,p) => s!"F{f} {pathStr p}") ++
      ") and your workspace has edits on it. Resolve them (write what all sides meant, then mochi resolve F<n> ... --workspace " ++
      wsId ws ++ "), or make a workspace on main (mochi workspace new NAME --base head) and copy your edits into it")
  else if !((parseReads inp.reads).filter fun p => fileAt (st.changeView n) p != fileAt (st.changeView h) p).isEmpty then
    failA json "refresh refused: since your last landing you read files main has changed; make a workspace on main"
  else
    syncActs dir inp.files (Agent.viewFilesAny st (st.changeView h)) ++
    refreshMark dir ((st.changeView h).get treePath).treeOps.toList (Base.change h) ++
    (if json then [outJ (.obj [("ok",.bool true),("workspace",.str (wsId ws)),("from",.num n),
      ("base",.num h),("conflicted",.arr (uh.map fun (_,p) => .str (pathStr p))),("exit",.num exitOk)])]
     else [say s!"workspace {wsId ws} moved from change {n} to change {h} (it had no edits)\n"] ++
       uh.map fun (_,p) => say s!"conflicted on main: {pathStr p} (mochi conflicts)\n") ++
    [event inp.now "refresh" [("workspace",.str (wsId ws)),("from",.num n),("base",.num h)],.exit exitOk]

/-- Reuse each view's lazy path/content index across the loop. -/
def stateConflictedM (st : FState) (inp : Input) (json : Bool) (ws : String)
    (n h : Nat) (us uh : List (Nat × List String)) : List Action :=
  let nc := Agent.fileCache (st.changeView n)
  let hc := Agent.fileCache (st.changeView h)
  let dir := wsDir ws
  let mine := mkWorkspace (inp.files.filter fun (p,_) => !p.contains ".mochi")
  if mine != Agent.viewFilesAny st (st.changeView n) then
    if us.isEmpty then refuseOpen json (wsId ws) uh else
    failA json (s!"refresh refused: your base (change {n}) has conflicts (" ++
      ", ".intercalate (us.map fun (f,p) => s!"F{f} {pathStr p}") ++
      ") and your workspace has edits on it. Resolve them (write what all sides meant, then mochi resolve F<n> ... --workspace " ++
      wsId ws ++ "), or make a workspace on main (mochi workspace new NAME --base head) and copy your edits into it")
  else if !((parseReads inp.reads).filter fun p => nc.lookup p != hc.lookup p).isEmpty then
    failA json "refresh refused: since your last landing you read files main has changed; make a workspace on main"
  else
    syncActs dir inp.files (Agent.viewFilesAny st (st.changeView h)) ++
    refreshMark dir ((st.changeView h).get treePath).treeOps.toList (Base.change h) ++
    (if json then [outJ (.obj [("ok",.bool true),("workspace",.str (wsId ws)),("from",.num n),
      ("base",.num h),("conflicted",.arr (uh.map fun (_,p) => .str (pathStr p))),("exit",.num exitOk)])]
     else [say s!"workspace {wsId ws} moved from change {n} to change {h} (it had no edits)\n"] ++
       uh.map fun (_,p) => say s!"conflicted on main: {pathStr p} (mochi conflicts)\n") ++
    [event inp.now "refresh" [("workspace",.str (wsId ws)),("from",.num n),("base",.num h)],.exit exitOk]

@[csimp] theorem stateConflicted_eq_M : @stateConflicted = @stateConflictedM := by
  funext st inp json ws n h us uh
  unfold stateConflictedM
  simp only [Agent.fileCache_lookup] <;> rfl


theorem readConflicted_eq {R : Rd} {st : FState} (hR : R.Agrees st) (I : st.Inv)
    (inp : Input) (files : WorkspaceB) (hfiles : files.toW = inp.files)
    (json : Bool) (ws : String) (n h : Nat) (us uh : List (Nat × List String)) :
    readConflicted R inp files json ws n h us uh = stateConflicted st inp json ws n h us uh := by
  simp only [readConflicted, stateConflicted, eqFiles_eq, mkWorkspaceB_toW, toW_filterPath,
    viewFilesAnyB_eq hR I, syncActsB_eq, moved_eq hR I, hfiles,
    -- the refresh's own two writes are the same list on both sides: the reader answers the
    -- base's tree as the loaded state's view does (C27-R-refresh-drops-modes)
    baseGetRd_eq hR I]
  rfl

def postSidesRd (R : Rd) (inp : Input) (files : WorkspaceB) (ws : String) (n h : Nat)
    (acts : List Action) : List Action :=
  if !endsOk acts then acts else
  let uh := undecidedRd R (some h) []
  if uh.isEmpty then acts else
  let mine := mkWorkspaceB (files.filter fun (p,_) => !p.contains ".mochi")
  if !eqFiles mine (viewFilesAnyB R (some n)) then acts else
  acts ++ sideWritesRd R h (wsDir ws) uh

theorem postSidesRd_eq {R : Rd} {s st : FState} (hR : R.Agrees s) (I : s.Inv)
    (inp : Input) (files : WorkspaceB) (hfiles : files.toW = inp.files) (ws : String) (j : Bool) (n h : Nat)
    (hb : Base.parse inp.base = some (.change n)) (ht : refreshTarget ws st = some (s,h))
    (acts : List Action) :
    postSidesRd R inp files ws n h acts = refreshSides (.refresh ws j) inp st acts := by
  simp only [postSidesRd, refreshSides, hb, ht, undecidedRd_eq hR I, eqFiles_eq,
    mkWorkspaceB_toW, toW_filterPath, viewFilesAnyB_eq hR I, hfiles, sideWritesRd_eq hR I]
  rfl

def mapRefreshReply (f : List Action → List Action) (p : Plan) : Plan :=
  match p.reply with
  | .acts msgs => {p with reply := .acts (f msgs)}
  | _ => p

set_option maxHeartbeats 1000000 in
theorem daemon_refresh_post (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat)
    (st : FState) (o l : ByteArray) (inp : InputB) (ws : String) (j : Bool)
    (hg : (prov && hotGate st) = true) :
    daemonPlan prov (some rows) now (.agent (.refresh ws j) inp) ⟨o,l,.ok st⟩ =
      mapRefreshReply (refreshSides (.refresh ws j) {inp.toInput with now} st)
        (actionsPlan (refreshActsOnRK rows hotRep {inp.toInput with now} j ws
          ⟨fun _ => o.toList⟩ ⟨fun _ => l.toList⟩ st)) := by
  have hg' : prov = true ∧ hotGate st = true := by simpa only [Bool.and_eq_true] using hg
  obtain ⟨hprov,hgate⟩ := hg'
  subst prov
  simp_all [daemonPlan, mkOfG, mkOfB, planOnXKP, fixPlanKP, retryFixKP, retryFix,
    planOnBRR, agentOnBRR, runAOnGRR, ReqB.toReq, InputB.toInput, Mochi.Remote.bl,
    BA.toList_eq, actionsPlan, mapRefreshReply]

def singleClean (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n h : ChangeId) : Option (List Action) :=
  if !R.main.contains n then none else
  if !wfB (mkWorkspaceB files).paths then none else
  let o := snapshotObjRd R (mkWorkspaceB files) (some n) (wsId ws) "refresh" []
  if R.hasObj (objHash (cobjC.enc o)) then none else
  let A := PreviewRd.result R o
  some (match ReportRd.report A o.id with
    | .error e => failA json e
    | .ok (c, r) => readResult rows inp files json ws R A n h c r)


theorem singleClean_eq (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n h : Nat)
    (un : undecidedRd R (some n) [] = []) (uh : undecidedRd R (some h) [] = []) :
    singleClean R rows inp files json ws n h = single R rows inp files json ws n h := by
  simp only [singleClean, single, un, uh, List.isEmpty_nil, Bool.true_and, Bool.not_true,
    Bool.false_eq_true, ite_false]
  rfl

def singleAny (R : Rd) (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n h : Nat) : Option (List Action) :=
  let us := undecidedRd R (some n) []
  let uh := undecidedRd R (some h) []
  if !us.isEmpty || !uh.isEmpty then some (readConflicted R inp files json ws n h us uh)
  else singleClean R rows inp files json ws n h

theorem stateConflicted_first (st : FState) (its : FState → Except String (List Item))
    (rep : FState → ChangeId → Except String (FState × Change Mochi.Impl.R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (n h : Nat)
    (hu : (!(undecided st (some n) []).isEmpty || !(undecided st (some h) []).isEmpty) = true) :
    refreshOnFIK its rep inp json ws o l st n h =
      stateConflicted st inp json ws n h (undecided st (some n) []) (undecided st (some h) []) := by
  unfold refreshOnFIK
  simp only [hu, ite_true]
  rfl

set_option maxHeartbeats 1000000 in
theorem singleAny_sound {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (rows : List (ChangeId × List Flag)) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (n h : Nat) (o l : Thunk Bytes) (acts : List Action)
    (hr : singleAny R rows inp files json ws n h = some acts) :
    refreshOnFIK (itemsC rows) hotRep {inp with files := files.toW} json ws o l st n h = acts := by
  unfold singleAny at hr
  dsimp only at hr
  split at hr
  · next hu =>
    have hu' := hu
    simp only [undecidedRd_eq hR I] at hu' hr
    rw [stateConflicted_first st (itemsC rows) hotRep _ json ws o l n h hu']
    have he := readConflicted_eq hR I {inp with files := files.toW} files rfl json ws n h
      (undecided st (some n) []) (undecided st (some h) [])
    change readConflicted R inp files json ws n h _ _ = _ at he
    rw [← he]
    exact Option.some.inj hr
  · next hu =>
    have hs : (undecidedRd R (some n) []).isEmpty = true ∧ (undecidedRd R (some h) []).isEmpty = true := by
      simpa using hu
    rw [singleClean_eq R rows inp files json ws n h (List.isEmpty_iff.1 hs.1) (List.isEmpty_iff.1 hs.2)] at hr
    exact single_sound hl I hR rows inp files json ws n h o l acts hr

end Mochi.Foot.RefreshRd

