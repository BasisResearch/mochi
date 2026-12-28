import Mochi.Remote.PlanTabI
import Mochi.Hot.TabIU
import Mochi.Hot.LandBU
import Mochi.Hot.ThunkedKU

/-!
# The daemon's land path, leaving an untouched conflicted file alone

`PlanTabI`'s land path, with the patch of the files the landing leaves alone
threaded down to the snapshot (`doSnapshotGU`) and P4's rewrite of the
workspace passed in rather than recomputed -- the gate decides what is left
alone against the workspace the snapshot will see. The gate itself is
`undecidedOn`, and a prior landing is recognised through `priorLandingWBU`,
which can see a landing on a base that still carries a conflict.

Each step is the step it twins where the patch is empty (`..._empty`), so every
landing that leaves nothing alone is planned exactly as before, table and all.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def snapOnGU (P : SidePatch) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) : List Action :=
  if !wfB (mkWorkspaceB files).paths then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshotGU P tab (mkWorkspaceB files) on ag it rd with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

/-- `snapOnGU` for a landing that also sets modes. -/
def snapOnGUFolded (P : SidePatch) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  if !wfB (mkWorkspaceB files).paths then [.err "the directory is not a valid workspace\n"] else
  match st.doSnapshotGUFolded P tab (mkWorkspaceB files) on ag it rd ms with
  | .ok (_, acts) => acts
  | .error e => [.err (e ++ "\n")]

/-- Nothing to fold is `snapOnGU` itself. -/
theorem snapOnGUFolded_nil (P : SidePatch) (tab : Option TabI) (st : FState) (files : WorkspaceB)
    (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    snapOnGUFolded P tab st files on ag it rd [] = snapOnGU P tab st files on ag it rd := by
  unfold snapOnGUFolded snapOnGU
  rw [FState.doSnapshotGUFolded_nil]

theorem snapOnGU_empty {P : SidePatch} (h : P.isEmpty = true) (tab : Option TabI) (st : FState)
    (files : WorkspaceB) (on : Option ChangeId) (ag it : String) (rd : List (List String)) :
    snapOnGU P tab st files on ag it rd = snapOnG tab st files on ag it rd := by
  unfold snapOnGU snapOnG
  rw [doSnapshotGU_empty h]
  rfl

def landStoreOnKGU (P : SidePatch) (tab : Option TabI) (o l : Thunk Bytes) (st : FState)
    (files : WorkspaceB) (_dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (cid : ChangeId) : List Action :=
  let a1 := snapOnGU P tab st files on ag it rd
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- `landStoreOnKGU` for a landing that also sets modes. -/
def landStoreOnKGUFolded (P : SidePatch) (tab : Option TabI) (o l : Thunk Bytes) (st : FState)
    (files : WorkspaceB) (_dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (cid : ChangeId) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let a1 := snapOnGUFolded P tab st files on ag it rd ms
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- Nothing to fold is `landStoreOnKGU` itself. -/
theorem landStoreOnKGUFolded_nil (P : SidePatch) (tab : Option TabI) (o l : Thunk Bytes) (st : FState) (files : WorkspaceB)
    (_dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKGUFolded P tab o l st files _dir ag it rd on cid [] = landStoreOnKGU P tab o l st files _dir ag it rd on cid := by
  unfold landStoreOnKGUFolded landStoreOnKGU
  rw [snapOnGUFolded_nil]

theorem landStoreOnKGU_empty {P : SidePatch} (h : P.isEmpty = true) (tab : Option TabI)
    (o l : Thunk Bytes) (st : FState) (files : WorkspaceB) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKGU P tab o l st files dir ag it rd on cid =
      landStoreOnKG tab o l st files dir ag it rd on cid := by
  unfold landStoreOnKGU landStoreOnKG
  rw [snapOnGU_empty h]
  rfl

def landWithOnHKGU (P : SidePatch) (tab : Option TabI) (inp : Input) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) : List Action :=
  let sa := landStoreOnKGU P tab o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnHKGU` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnHKGUFolded (P : SidePatch) (tab : Option TabI) (inp : Input) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnKGUFolded P tab o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

theorem landWithOnHKGU_empty {P : SidePatch} (h : P.isEmpty = true) (tab : Option TabI) (inp : Input)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) :
    landWithOnHKGU P tab inp json ws o l st dir ag it rd on cid extra pr =
      landWithOnHKG tab inp json ws o l st dir ag it rd on cid extra pr := by
  unfold landWithOnHKGU landWithOnHKG
  rw [landStoreOnKGU_empty h]
  rfl

def landCheckedOnHKGU (P : SidePatch) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (pr : WorkspaceB × List (List String × String)) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    List Action :=
  let acts := landWithOnHKGU P tab inp json ws o l st dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingWBU st2 (preHint st st2 cid) ag it b files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingWBU st3 (preHint2 st st3 cid) ag it b files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

/-- `priorLandingWBU` is `priorLandingWB` of every state whose `main` carries no
conflicted file (`priorLandingWBU_eq`, `priorLandingWU_eq`). -/
def PLAgreesB (files : WorkspaceB) : Prop :=
  ∀ (s : FState) (pre : ChangeId → Option FState) (ag it : String) (b : Base),
    priorLandingWBU s pre ag it b files = priorLandingWB s pre ag it b files

theorem landCheckedOnHKGU_empty {P : SidePatch} (h : P.isEmpty = true) (tab : Option TabI)
    (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (hpl : PLAgreesB files) :
    landCheckedOnHKGU P tab inp files json ws o l st (p4OnB st files on) dir ag it rd b on cid extra =
      landCheckedOnHKG tab inp files json ws o l st dir ag it rd b on cid extra := by
  unfold landCheckedOnHKGU landCheckedOnHKG
  have hp := hpl
  unfold PLAgreesB at hp
  simp only [landWithOnHKGU_empty h, hp]
  rfl

/-- **The daemon's land path with the overlap-only gate.** -/
def runLandHKGU (tab : Option TabI) (inp : Input) (files : WorkspaceB) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (o l : Thunk Bytes)
    (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some b =>
    match priorLandingWBU st (preSt st) (ag.getD (wsId ws)) it b files with
    | some c => retryActsB inp files json (wsId ws) dir o.get l.get b c fun _ _ _ _ => ([], [], exitOk)
    | none =>
    if !(baseOn st b).2 then
      failA json "main has moved since this workspace was checked out from the head; make a new workspace"
    else
      let rd := rd ++ parseReads inp.reads
      let gr := buildReadsB inp files st (baseOn st b).1 rd
      let fs := fieldStatusB st (baseOn st b).1 files
      let pr := p4OnB st files (baseOn st b).1
      let la := leftAloneB st (mkWorkspaceB pr.1) (baseOn st b).1
      let us := undecidedOn st la (baseOn st b).1 []
      if !us.isEmpty then failA json (undecidedMsg us) else
      landCheckedOnHKGU (sidePatch st la) tab inp files json (wsId ws) o l st pr dir
        (ag.getD (wsId ws)) it (rd ++ gr) b (baseOn st b).1 st.nextChange
        (withBuildReads json gr (withFieldsB inp files json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))

/-- **With nothing left alone, the daemon's own land path.** -/
theorem runLandHKGU_eq (tab : Option TabI) (inp : Input) (files : WorkspaceB) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (o l : Thunk Bytes)
    (st : FState)
    (hla : ∀ b : Base, leftAloneB st (mkWorkspaceB (p4OnB st files (baseOn st b).1).1)
      (baseOn st b).1 = [])
    (hpl : PLAgreesB files) :
    runLandHKGU tab inp files ws ag it rd json o l st =
      runLandHKG tab inp files ws ag it rd json o l st := by
  have hp := hpl
  unfold PLAgreesB at hp
  unfold runLandHKGU runLandHKG
  simp only [hla, undecidedOn_nil, hp,
    landCheckedOnHKGU_empty (sidePatch_nil st) (hpl := hpl)]
  rfl

end Mochi.Impl.Agent

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

/-! ## The same over `SnapB`

`PlanTabI`'s `SnapB` planner, which is what `Foot/Iface.daemonPlan` is and what
`footcheck_p4` compares a footprint plan against. Same shape as the `SnapT`
chain in `PlanTU`, so the footprint's twins have something to be equal to.
-/

def agentLandGU (tab : Option TabI) (prov : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapB) : List Action :=
  match S.st with
  | .error e => failA j e
  | .ok st =>
    if prov && hotGate st then
      runLandHKGU tab inp files ws ag it rd j ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st
    else runAOnFKU (.land ws ag it rd j) { inp with files := files.toW }
      ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st

def planLandGU (tab : Option TabI) (prov : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapB) : Plan :=
  let (b, msgs) := Crash.batchOf (agentLandGU tab prov ws ag it rd j inp files S)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

def planLandXKGU (tab : Option TabI) (prov : Bool) (kept : Option PreK) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapB) : Plan :=
  let inp : Input := { i.meta with now := now }
  fixPlanLandB prov kept ws ag it rd j inp i.files S fun _ =>
    planLandGU tab prov ws ag it rd j inp i.files S

/-- **`PlanTabI`'s planner over `SnapB`, with the overlap-only gate.** -/
def mkOfGU (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    (tab : Option TabI) (now : Nat) : ReqB → SnapB → Plan
  | .agent (.land ws ag it rd j) i, S => planLandXKGU tab prov kept now ws ag it rd j i S
  | r, S => mkOfB prov rows kept now r S

end Mochi.Remote
