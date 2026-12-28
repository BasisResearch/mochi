import Mochi.Remote.PlanXKB
import Mochi.Hot.TabI
import Mochi.Hot.ViewFilesA

/-!
# C27-S4: the daemon's land plan with the kept table of line ids (any base)

The land path of `PlanXKB` with the table (`TabI`) passed down to the
snapshot (`doSnapshotG`). Each step is proved equal to its `B` step when the
table is OK for the state the landing is planned on (`TabIFor`), so
`mkOfG_eq`: the daemon's plan is `mkOfB`'s, hence `mkOf`'s.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def snapOnG (tab : Option TabI) (st : FState) (files : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) : List Action :=
  if !wfB (mkWorkspaceB files).paths then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshotG tab (mkWorkspaceB files) on ag it rd with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

/-- `snapOnG` for a landing that also sets modes. -/
def snapOnGFolded (tab : Option TabI) (st : FState) (files : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  if !wfB (mkWorkspaceB files).paths then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshotGFolded tab (mkWorkspaceB files) on ag it rd ms with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

/-- Nothing to fold is `snapOnG` itself. -/
theorem snapOnGFolded_nil (tab : Option TabI) (st : FState) (files : WorkspaceB) (on : Option ChangeId) (ag it : String)
    (rd : List (List String)) :
    snapOnGFolded tab st files on ag it rd [] = snapOnG tab st files on ag it rd := by
  unfold snapOnGFolded snapOnG
  rw [FState.doSnapshotGFolded_nil]

def landStoreOnKG (tab : Option TabI) (o l : Thunk Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : List Action :=
  let a1 := snapOnG tab st files on ag it rd
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- `landStoreOnKG` for a landing that also sets modes. -/
def landStoreOnKGFolded (tab : Option TabI) (o l : Thunk Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let a1 := snapOnGFolded tab st files on ag it rd ms
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- Nothing to fold is `landStoreOnKG` itself. -/
theorem landStoreOnKGFolded_nil (tab : Option TabI) (o l : Thunk Bytes) (st : FState) (files : WorkspaceB) (_dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKGFolded tab o l st files _dir ag it rd on cid [] = landStoreOnKG tab o l st files _dir ag it rd on cid := by
  unfold landStoreOnKGFolded landStoreOnKG
  rw [snapOnGFolded_nil]

def landWithOnHKG (tab : Option TabI) (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) : List Action :=
  let sa := landStoreOnKG tab o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnHKG` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnHKGFolded (tab : Option TabI) (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnKGFolded tab o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

def landCheckedOnHKG (tab : Option TabI) (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let pr := p4OnB st files on
  let acts := landWithOnHKG tab inp json ws o l st dir ag it rd on cid extra pr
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
      | .ok st3 =>
        if priorLandingWB st3 (preHint2 st st3 cid) ag it b files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

def runLandHKG (tab : Option TabI) (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String) (it : String)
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
      landCheckedOnHKG tab inp files json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
        b (baseOn st b).1 st.nextChange
        (withBuildReads json gr (withFieldsB inp files json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))

theorem snapOnG_eq {st : FState} {tab : Option TabI} (h : TabIFor st tab) (files : WorkspaceB) (on : Option ChangeId)
    (ag it : String) (rd : List (List String)) : snapOnG tab st files on ag it rd = snapOnB st files on ag it rd := by
  unfold snapOnG snapOnB
  rw [doSnapshotG_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

theorem landStoreOnKG_eq {st : FState} {tab : Option TabI} (h : TabIFor st tab) (o l : Thunk Bytes) (files : WorkspaceB)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKG tab o l st files dir ag it rd on cid = landStoreOnKB o l st files dir ag it rd on cid := by
  unfold landStoreOnKG landStoreOnKB
  rw [snapOnG_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

theorem landWithOnHKG_eq {st : FState} {tab : Option TabI} (h : TabIFor st tab) (inp : Input) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) :
    landWithOnHKG tab inp json ws o l st dir ag it rd on cid extra pr =
      landWithOnHKB inp json ws o l st dir ag it rd on cid extra pr := by
  unfold landWithOnHKG landWithOnHKB
  rw [landStoreOnKG_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

theorem landCheckedOnHKG_eq {st : FState} {tab : Option TabI} (h : TabIFor st tab) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (dir ag it : String) (rd : List (List String)) (b : Base)
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    landCheckedOnHKG tab inp files json ws o l st dir ag it rd b on cid extra =
      landCheckedOnHKB inp files json ws o l st dir ag it rd b on cid extra := by
  unfold landCheckedOnHKG landCheckedOnHKB
  simp only [landWithOnHKG_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

theorem runLandHKG_eq {st : FState} {tab : Option TabI} (h : TabIFor st tab) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (o l : Thunk Bytes) :
    runLandHKG tab inp files ws ag it rd json o l st = runLandHKB inp files ws ag it rd json o l st := by
  unfold runLandHKG runLandHKB
  simp only [landCheckedOnHKG_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

end Mochi.Impl.Agent

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

/-- The table is OK for the snapshot's state. -/
def TabIForS (S : SnapB) (tab : Option TabI) : Prop := ∀ st, S.st = .ok st → TabIFor st tab

def agentLandG (tab : Option TabI) (prov : Bool) (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) (S : SnapB) : List Action :=
  match S.st with
  | .error e => failA j e
  | .ok st =>
    if prov && hotGate st then runLandHKG tab inp files ws ag it rd j ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st
    else runAOnFK (.land ws ag it rd j) { inp with files := files.toW } ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st

def planLandG (tab : Option TabI) (prov : Bool) (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) (S : SnapB) : Plan :=
  let (b, msgs) := Crash.batchOf (agentLandG tab prov ws ag it rd j inp files S)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

def planLandXKG (tab : Option TabI) (prov : Bool) (kept : Option PreK) (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapB) : Plan :=
  let inp : Input := { i.meta with now := now }
  fixPlanLandB prov kept ws ag it rd j inp i.files S fun _ => planLandG tab prov ws ag it rd j inp i.files S

theorem agentLandG_eq {S : SnapB} {tab : Option TabI} (h : TabIForS S tab) (prov : Bool) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) :
    agentLandG tab prov ws ag it rd j inp files S = agentLandB prov ws ag it rd j inp files S := by
  unfold agentLandG agentLandB
  cases hs : S.st with
  | error e => rfl
  | ok st => simp only [runLandHKG_eq (h st hs)]

theorem planLandG_eq {S : SnapB} {tab : Option TabI} (h : TabIForS S tab) (prov : Bool) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) :
    planLandG tab prov ws ag it rd j inp files S = planLandB prov ws ag it rd j inp files S := by
  unfold planLandG planLandB
  rw [agentLandG_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

theorem planLandXKG_eq {S : SnapB} {tab : Option TabI} (h : TabIForS S tab) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) :
    planLandXKG tab prov kept now ws ag it rd j i S = planLandXKB prov kept now ws ag it rd j i S := by
  unfold planLandXKG planLandXKB
  simp only [planLandG_eq h]
  all_goals (repeat (first | rfl | (split <;> (try (rename_i heq; simp only [heq] at *)) <;> (try rfl))))

/-- **The daemon's planner with the table**: a landing against the table, any other request as `mkOfB`. -/
def mkOfG (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (tab : Option TabI)
    (now : Nat) : ReqB → SnapB → Plan
  | .agent (.land ws ag it rd j) i, S => planLandXKG tab prov kept now ws ag it rd j i S
  | r, S => mkOfB prov rows kept now r S

theorem mkOfG_eq {S : SnapB} {tab : Option TabI} (h : TabIForS S tab) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (now : Nat) (r : ReqB) :
    mkOfG prov rows kept tab now r S = mkOfB prov rows kept now r S := by
  unfold mkOfG
  split
  · rw [planLandXKG_eq h]; rfl
  · rfl

end Mochi.Remote
