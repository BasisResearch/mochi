import Mochi.Remote.PlanXKB
import Mochi.Hot.TabK

/-!
# C27-S4: the daemon's land plan with the kept table of the tip's lines

The land path of `PlanXKB` with the table (`TabK`) passed down to the
snapshot (`doSnapshotT`). Each step is proved equal to its `B` step when the
table is OK for the state the landing is planned on (`TabFor`), so
`mkOfT_eq`: the daemon's plan is `mkOfB`'s, hence `mkOf`'s.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def snapOnT (tab : Option Tab) (st : FState) (files : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) : List Action :=
  if !wfB (mkWorkspaceB files).paths then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshotT tab (mkWorkspaceB files) on ag it rd with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

/-- `snapOnT` for a landing that also sets modes. -/
def snapOnTFolded (tab : Option Tab) (st : FState) (files : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  if !wfB (mkWorkspaceB files).paths then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshotTFolded tab (mkWorkspaceB files) on ag it rd ms with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

/-- Nothing to fold is `snapOnT` itself. -/
theorem snapOnTFolded_nil (tab : Option Tab) (st : FState) (files : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) :
    snapOnTFolded tab st files on ag it rd [] = snapOnT tab st files on ag it rd := by
  unfold snapOnTFolded snapOnT
  rw [FState.doSnapshotTFolded_nil]

def landStoreOnKT (tab : Option Tab) (o l : Thunk Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : List Action :=
  let a1 := snapOnT tab st files on ag it rd
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- `landStoreOnKT` for a landing that also sets modes. -/
def landStoreOnKTFolded (tab : Option Tab) (o l : Thunk Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let a1 := snapOnTFolded tab st files on ag it rd ms
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- Nothing to fold is `landStoreOnKT` itself. -/
theorem landStoreOnKTFolded_nil (tab : Option Tab) (o l : Thunk Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKTFolded tab o l st files _dir ag it rd on cid [] = landStoreOnKT tab o l st files _dir ag it rd on cid := by
  unfold landStoreOnKTFolded landStoreOnKT
  rw [snapOnTFolded_nil]

def landWithOnHKT (tab : Option Tab) (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) : List Action :=
  let sa := landStoreOnKT tab o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnHKT` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnHKTFolded (tab : Option Tab) (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnKTFolded tab o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

def landCheckedOnHKT (tab : Option Tab) (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let pr := p4OnB st files on
  let acts := landWithOnHKT tab inp json ws o l st dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingWB st2 (preHint st st2 cid) ag it b files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok stN =>
        if priorLandingWB stN (preHint2 st stN cid) ag it b files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

def runLandHKT (tab : Option Tab) (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (json : Bool) (o l : Thunk Bytes) (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some b =>
    match priorLandingWB st (preSt st) (ag.getD (wsId ws)) it b files with
    | some c => retryActsB inp files json (wsId ws) dir o.get l.get b c fun _ _ _ _ => ([], [], exitOk)
    | none =>
    if !(baseOn st b).2 then
      failA json "main has moved since this workspace was checked out from the head; make a new workspace"
    else
      let rd := rd ++ parseReads inp.reads
      let gr := buildReadsB inp files st (baseOn st b).1 rd
      let fs := fieldStatusB st (baseOn st b).1 files
      let us := undecided st (baseOn st b).1 []
      if !us.isEmpty then failA json (undecidedMsg us) else
      landCheckedOnHKT tab inp files json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
        b (baseOn st b).1 st.nextChange
        (withBuildReads json gr (withFieldsB inp files json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))

theorem snapOnT_eq {st : FState} {tab : Option Tab} (h : TabFor st tab) (files : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) : snapOnT tab st files on ag it rd = snapOnB st files on ag it rd := by
  unfold snapOnT snapOnB
  rw [doSnapshotT_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

theorem landStoreOnKT_eq {st : FState} {tab : Option Tab} (h : TabFor st tab) (o l : Thunk Bytes) (files : WorkspaceB)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKT tab o l st files dir ag it rd on cid = landStoreOnKB o l st files dir ag it rd on cid := by
  unfold landStoreOnKT landStoreOnKB
  rw [snapOnT_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

theorem landWithOnHKT_eq {st : FState} {tab : Option Tab} (h : TabFor st tab) (inp : Input) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) :
    landWithOnHKT tab inp json ws o l st dir ag it rd on cid extra pr =
      landWithOnHKB inp json ws o l st dir ag it rd on cid extra pr := by
  unfold landWithOnHKT landWithOnHKB
  rw [landStoreOnKT_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

theorem landCheckedOnHKT_eq {st : FState} {tab : Option Tab} (h : TabFor st tab) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (dir ag it : String) (rd : List (List String)) (b : Base)
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    landCheckedOnHKT tab inp files json ws o l st dir ag it rd b on cid extra =
      landCheckedOnHKB inp files json ws o l st dir ag it rd b on cid extra := by
  unfold landCheckedOnHKT landCheckedOnHKB
  simp only [landWithOnHKT_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

theorem runLandHKT_eq {st : FState} {tab : Option Tab} (h : TabFor st tab) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (o l : Thunk Bytes) :
    runLandHKT tab inp files ws ag it rd json o l st = runLandHKB inp files ws ag it rd json o l st := by
  unfold runLandHKT runLandHKB
  simp only [landCheckedOnHKT_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

end Mochi.Impl.Agent

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

/-- The table is OK for the snapshot's state. -/
def TabForS (S : SnapB) (tab : Option Tab) : Prop := ∀ st, S.st = .ok st → TabFor st tab

def agentLandT (tab : Option Tab) (prov : Bool) (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) (S : SnapB) : List Action :=
  match S.st with
  | .error e => failA j e
  | .ok st =>
    if prov && hotGate st then runLandHKT tab inp files ws ag it rd j ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st
    else runAOnFK (.land ws ag it rd j) { inp with files := files.toW } ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st

def planLandT (tab : Option Tab) (prov : Bool) (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) (S : SnapB) : Plan :=
  let (b, msgs) := Crash.batchOf (agentLandT tab prov ws ag it rd j inp files S)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

def planLandXKT (tab : Option Tab) (prov : Bool) (kept : Option PreK) (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapB) : Plan :=
  let inp : Input := { i.meta with now := now }
  fixPlanLandB prov kept ws ag it rd j inp i.files S fun _ => planLandT tab prov ws ag it rd j inp i.files S

theorem agentLandT_eq {S : SnapB} {tab : Option Tab} (h : TabForS S tab) (prov : Bool) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) :
    agentLandT tab prov ws ag it rd j inp files S = agentLandB prov ws ag it rd j inp files S := by
  unfold agentLandT agentLandB
  cases hs : S.st with
  | error e => rfl
  | ok st => simp only [runLandHKT_eq (h st hs)]

theorem planLandT_eq {S : SnapB} {tab : Option Tab} (h : TabForS S tab) (prov : Bool) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) :
    planLandT tab prov ws ag it rd j inp files S = planLandB prov ws ag it rd j inp files S := by
  unfold planLandT planLandB
  rw [agentLandT_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

theorem planLandXKT_eq {S : SnapB} {tab : Option Tab} (h : TabForS S tab) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) :
    planLandXKT tab prov kept now ws ag it rd j i S = planLandXKB prov kept now ws ag it rd j i S := by
  unfold planLandXKT planLandXKB
  simp only [planLandT_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

/-- **The daemon's planner with the table**: a landing against the table, any other request as `mkOfB`. -/
def mkOfT (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (tab : Option Tab)
    (now : Nat) : ReqB → SnapB → Plan
  | .agent (.land ws ag it rd j) i, S => planLandXKT tab prov kept now ws ag it rd j i S
  | r, S => mkOfB prov rows kept now r S

theorem mkOfT_eq {S : SnapB} {tab : Option Tab} (h : TabForS S tab) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (now : Nat) (r : ReqB) :
    mkOfT prov rows kept tab now r S = mkOfB prov rows kept now r S := by
  unfold mkOfT
  split
  · rw [planLandXKT_eq h]; rfl
  · rfl

end Mochi.Remote
