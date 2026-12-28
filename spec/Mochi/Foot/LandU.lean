import Mochi.Foot.Land
import Mochi.Remote.PlanTabIU

/-!
# The land planner on a footprint, with the overlap-only gate

`Foot/Land.lean`'s land chain is the daemon's land path on a footprint
(C27-S4-P4): `landStoreOnKG` for the store part, P5's `replyF` for the reply,
and the whole thing planned with neither of the daemon's caches. It was not in
the change that routed landings through `snapshotU`
(C27-R-land-on-conflicted-base), so on its own it still re-creates a conflicted
file of its base -- silently settling the conflict, which is exactly what the
overlap-only gate exists to prevent. That does not bite yet, because nothing
reaches it but `footcheck_p4`; it would bite the moment the footprint planner
is what the daemon runs.

This file is the chain's `U` twin, step for step, standing to the `HKGU` chain
exactly as the originals stand to the `HKG` one: `landWithOnFU_eq`,
`landCheckedOnFU_eq`, `runLandFU_eq`, `agentLandFU_eq`, `planLandXKFU_eq`, and
`planLandFU_onState` -- the footprint plan is the loaded plan on the store's own
bytes, now of the routed planners on both sides.
-/

namespace Mochi.Remote

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- `daemonPlan` with the overlap-only gate: what `footcheck_p4` compares a
footprint plan against. -/
def daemonPlanU (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat) :
    ReqB → SnapB → Plan :=
  mkOfGU prov rows none none now

end Mochi.Remote

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast Mochi.Remote
open Mochi.Forge Mochi.Forge.Json

/-- `landWithOnHKGU` without the line-id table, the reply through `replyF`. -/
def landWithOnFU (P : SidePatch) (replyF : LandReplyF) (inp : Input) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (F : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) : List Action :=
  let sa := landStoreOnKGU P none o l F pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn F sa with
  | some (.ok F2) => noOut json sa ++
      replyF (Rd.ofState F2) inp json ws dir cid extra pr.2 false (reportDataOnH F2 (HotIx.build F2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnFU` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnFUFolded (P : SidePatch) (replyF : LandReplyF) (inp : Input) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (F : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnKGUFolded P none o l F pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn F sa with
  | some (.ok F2) => noOut json sa ++
      replyF (Rd.ofState F2) inp json ws dir cid extra pr.2 false (reportDataOnH F2 (HotIx.build F2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landCheckedOnHKGU` on a footprint, with P4's rewrite of the workspace
given rather than recomputed, as the `U` chain does throughout. -/
def landCheckedOnFU (P : SidePatch) (replyF : LandReplyF) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (F : FState)
    (pr : WorkspaceB × List (List String × String)) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    List Action :=
  let acts := landWithOnFU P replyF inp json ws o l F dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match F.extend (readLog x) (readLog y) with
  | .ok F2 =>
    let mode := modeStep F acts inp ag it
    if mode.isEmpty then
      (if priorLandingWBU F2 (preHint F F2 cid) ag it b files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match F.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok stN =>
        if priorLandingWBU stN (preHint2 F stN cid) ag it b files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

/-- **`runLandHKGU` on a footprint.** -/
def runLandFU (replyF : LandReplyF) (inp : Input) (files : WorkspaceB) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (json : Bool) (o l : Thunk Bytes)
    (F : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some b =>
    match priorLandingWBU F (preSt F) (ag.getD (wsId ws)) it b files with
    | some c => retryActsB inp files json (wsId ws) dir o.get l.get b c fun _ _ _ _ => ([], [], exitOk)
    | none =>
    if !(baseOn F b).2 then
      failA json "main has moved since this workspace was checked out from the head; make a new workspace"
    else
      let rd := rd ++ parseReads inp.reads
      let gr := buildReadsB inp files F (baseOn F b).1 rd
      let fs := fieldStatusB F (baseOn F b).1 files
      let pr := p4OnB F files (baseOn F b).1
      let la := leftAloneB F (mkWorkspaceB pr.1) (baseOn F b).1
      let us := undecidedOn F la (baseOn F b).1 []
      if !us.isEmpty then failA json (undecidedMsg us) else
      landCheckedOnFU (sidePatch F la) replyF inp files json (wsId ws) o l F pr dir
        (ag.getD (wsId ws)) it (rd ++ gr) b (baseOn F b).1 F.nextChange
        (withBuildReads json gr (withFieldsB inp files json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))

/-- `agentLandGU` on a footprint. -/
def agentLandFU (replyF : LandReplyF) (prov : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapB) : List Action :=
  match (withStoreObjs S).st with
  | .error e => failA j e
  | .ok F =>
    if prov && hotGate F then
      runLandFU replyF inp files ws ag it rd j ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ F
    else runAOnFKU (.land ws ag it rd j) { inp with files := files.toW }
      ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ F

/-- `planLandGU` on a footprint. -/
def planLandGFU (replyF : LandReplyF) (prov : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapB) : Plan :=
  let (b, msgs) := Crash.batchOf (agentLandFU replyF prov ws ag it rd j inp files S)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

/-- `planLandXKGU` on a footprint, with neither of the daemon's caches. -/
def planLandXKFU (replyF : LandReplyF) (prov : Bool) (now : Nat) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapB) : Plan :=
  let inp : Input := { i.meta with now := now }
  fixPlanLandB prov none ws ag it rd j inp i.files (withStoreObjs S) fun _ =>
    planLandGFU replyF prov ws ag it rd j inp i.files S

/-- **The land planner on a footprint, with the overlap-only gate.** -/
def planLandFU (replyF : LandReplyF) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (now : Nat) (_Rs : Rd) : ReqB → SnapB → Plan
  | .agent (.land ws ag it rd j) i, S => planLandXKFU replyF prov now ws ag it rd j i S
  | r, S => daemonPlanU prov rows now r S

/-! ## The twins stand to the `HKGU` chain as the originals do to `HKG` -/

theorem landWithOnFU_eq (P : SidePatch) (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (F : FState) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : WorkspaceB × List (List String × String)) :
    landWithOnFU P daemonReplyF inp json ws o l F dir ag it rd on cid extra pr =
      landWithOnHKGU P none inp json ws o l F dir ag it rd on cid extra pr := by
  unfold landWithOnFU landWithOnHKGU daemonReplyF
  rfl

theorem landCheckedOnFU_eq (P : SidePatch) (inp : Input) (files : WorkspaceB) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (F : FState)
    (pr : WorkspaceB × List (List String × String)) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    landCheckedOnFU P daemonReplyF inp files json ws o l F pr dir ag it rd b on cid extra =
      landCheckedOnHKGU P none inp files json ws o l F pr dir ag it rd b on cid extra := by
  unfold landCheckedOnFU landCheckedOnHKGU
  simp only [landWithOnFU_eq]
  rfl

theorem runLandFU_eq (inp : Input) (files : WorkspaceB) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (json : Bool) (o l : Thunk Bytes) (F : FState) :
    runLandFU daemonReplyF inp files ws ag it rd json o l F =
      runLandHKGU none inp files ws ag it rd json o l F := by
  unfold runLandFU runLandHKGU
  simp only [landCheckedOnFU_eq]
  rfl

theorem agentLandFU_eq {o l : ByteArray} {st : FState} (h : FState.loadB o l = .ok st) (prov : Bool)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) :
    agentLandFU daemonReplyF prov ws ag it rd j inp files ⟨o, l, .ok st⟩ =
      agentLandGU none prov ws ag it rd j inp files ⟨o, l, .ok st⟩ := by
  unfold agentLandFU agentLandGU
  rw [withStoreObjs_self h]
  simp only [runLandFU_eq]

theorem planLandXKFU_eq {o l : ByteArray} {st : FState} (h : FState.loadB o l = .ok st) (prov : Bool)
    (now : Nat) (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (i : InputB) :
    planLandXKFU daemonReplyF prov now ws ag it rd j i ⟨o, l, .ok st⟩ =
      planLandXKGU none prov none now ws ag it rd j i ⟨o, l, .ok st⟩ := by
  have hp : (fun _ : Unit => planLandGFU daemonReplyF prov ws ag it rd j
        { i.meta with now := now } i.files ⟨o, l, .ok st⟩) =
      (fun _ : Unit => planLandGU none prov ws ag it rd j
        { i.meta with now := now } i.files ⟨o, l, .ok st⟩) := by
    funext _
    unfold planLandGFU planLandGU
    rw [agentLandFU_eq h]
  unfold planLandXKFU planLandXKGU
  simp only [withStoreObjs_self h, hp]

/-- **The footprint planner on the loaded state is the daemon's planner**, now
of the routed planners on both sides -- which is what `footcheck_p4` compares. -/
theorem planLandFU_onState {o l : ByteArray} {st : FState} (h : FState.loadB o l = .ok st)
    (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat) (Rs : Rd) (req : ReqB) :
    planLandFU daemonReplyF prov rows now Rs req ⟨o, l, .ok st⟩ =
      daemonPlanU prov rows now req ⟨o, l, .ok st⟩ := by
  unfold planLandFU daemonPlanU mkOfGU
  split
  · rw [planLandXKFU_eq h]
  · rfl

end Mochi.Foot
