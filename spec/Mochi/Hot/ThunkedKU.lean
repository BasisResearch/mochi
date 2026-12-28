import Mochi.Hot.ThunkedK
import Mochi.Impl.Agent.LandU

/-!
# The thunked land path, leaving an untouched conflicted file alone

`ThunkedK`'s land path with the patch threaded to the snapshot (`snapOnU`),
P4's rewrite passed in, the overlap-only gate, and the lenient recognition of a
prior landing. `runAOnFKU` is what the daemon runs when the hot gate does not
hold; everything but `land` is `runAOnFK`.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def landStoreOnKU (o l : Thunk Bytes) (st : FState) (P : SidePatch)
    (files : List (List String × Bytes)) (_dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) : List Action :=
  let a1 := snapOnU st P files on ag it rd
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- `landStoreOnKU` for a landing that also sets modes. -/
def landStoreOnKUFolded (o l : Thunk Bytes) (st : FState) (P : SidePatch)
    (files : List (List String × Bytes)) (_dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let a1 := snapOnUFolded st P files on ag it rd ms
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- Nothing to fold is `landStoreOnKU` itself. -/
theorem landStoreOnKUFolded_nil (o l : Thunk Bytes) (st : FState) (P : SidePatch)
    (files : List (List String × Bytes)) (_dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKUFolded o l st P files _dir ag it rd on cid [] = landStoreOnKU o l st P files _dir ag it rd on cid := by
  unfold landStoreOnKUFolded landStoreOnKU
  rw [snapOnUFolded_nil]

theorem landStoreOnKU_empty {P : SidePatch} (h : P.isEmpty = true) (o l : Thunk Bytes) (st : FState)
    (files : List (List String × Bytes)) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKU o l st P files dir ag it rd on cid = landStoreOnK o l st files dir ag it rd on cid := by
  unfold landStoreOnKU landStoreOnK
  rw [snapOnU_empty h]
  rfl

def landWithOnKU (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (P : SidePatch) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStoreOnKU o l st P pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnKU` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnKUFolded (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (P : SidePatch) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnKUFolded o l st P pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

theorem landWithOnKU_empty {P : SidePatch} (h : P.isEmpty = true) (inp : Input) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) :
    landWithOnKU inp json ws o l st P dir ag it rd on cid extra pr =
      landWithOnK inp json ws o l st dir ag it rd on cid extra pr := by
  unfold landWithOnKU landWithOnK
  rw [landStoreOnKU_empty h]
  rfl

def landCheckedOnKU (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (P : SidePatch) (pr : List (List String × Bytes) × List (List String × String))
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    List Action :=
  let acts := landWithOnKU inp json ws o l st P dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingWU st2 (preHint st st2 cid) ag it b inp.files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingWU st3 (preHint2 st st3 cid) ag it b inp.files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem landCheckedOnKU_empty {P : SidePatch} (h : P.isEmpty = true) (inp : Input) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (hpl : PLAgrees inp.files) :
    landCheckedOnKU inp json ws o l st P (p4FilesOn st inp.files on) dir ag it rd b on cid extra =
      landCheckedOnK inp json ws o l st dir ag it rd b on cid extra := by
  unfold landCheckedOnKU landCheckedOnK
  have hp := hpl
  unfold PLAgrees at hp
  simp only [landWithOnKU_empty h, hp]
  rfl

/-- **`runAOnFK` with the overlap-only gate.** -/
def runAOnFKU (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) : List Action :=
  let json := cmd.json
    match cmd with
    | .land ws ag it rd _ =>
      let dir := wsDir ws
      if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
      match Base.parse inp.base with
      | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
      | some b =>
        match priorLandingU st (ag.getD (wsId ws)) it b inp.files with
        | some c => retryActs inp json (wsId ws) dir o.get l.get b c fun _ _ _ _ => ([], [], exitOk)
        | none =>
        if !(baseOn st b).2 then
          failA json "main has moved since this workspace was checked out from the head; make a new workspace"
        else
          let rd := rd ++ parseReads inp.reads
          let gr := buildReads inp st (baseOn st b).1 rd
          let fs := fieldStatus st (baseOn st b).1 inp.files
          let pr := p4FilesOn st inp.files (baseOn st b).1
          let la := leftAlone st (mkWorkspace pr.1) (baseOn st b).1
          let us := undecidedOn st la (baseOn st b).1 []
          if !us.isEmpty then failA json (undecidedMsg us) else
          landCheckedOnKU inp json (wsId ws) o l st (sidePatch st la) pr dir (ag.getD (wsId ws)) it
            (rd ++ gr) b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))
    | cmd => runAOnFK cmd inp o l st

/-- **With nothing left alone, `runAOnFKU` is `runAOnFK`.** -/
theorem runAOnFKU_eq (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState)
    (hla : ∀ b : Base, leftAlone st (mkWorkspace (p4FilesOn st inp.files (baseOn st b).1).1)
      (baseOn st b).1 = [])
    (hpl : PLAgrees inp.files) :
    runAOnFKU cmd inp o l st = runAOnFK cmd inp o l st := by
  have hp := hpl
  unfold PLAgrees at hp
  cases cmd <;>
    simp only [runAOnFKU, runAOnFK, hla, undecidedOn_nil, priorLandingU, priorLanding, hp,
      landCheckedOnKU_empty (sidePatch_nil st) (hpl := hpl)] <;>
    rfl

end Mochi.Impl.Agent
