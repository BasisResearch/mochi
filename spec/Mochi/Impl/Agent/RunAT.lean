import Mochi.Impl.Agent.RunAU
import Mochi.Impl.Fast.LoadB

/-!
# C27-R-client-ux item 1: the local agent commands, from byte arrays

`Main.agent` ran `runARWU cmd inp co cl` on the store's two files as `Bytes`
(`List UInt8`), so `mochi land` and `mochi workspace status` on a 133 MB clone
built about 133 million cons cells before anything was computed and were killed
under a 4 GB limit; the daemon, which loads the same store with
`FState.loadB`, answers both in seconds.

The store's bytes are not what the commands need: every branch works from the
loaded state `st`, and `o`/`l` are used only where the landing path falls back
to reloading the store from the bytes it would write (`afterOn st acts = none`,
which holds only when a snapshot's actions are not appends of whole frames) and
by `retryActs`, which answers a repeated landing from the store's prefix. So
here the same functions with the bytes behind a `Thunk`, each proved equal to
the one it stands for with the thunk forced (`Thunk.pure o = ⟨fun _ => o⟩`, so
`..._eq` is `rfl` up to that substitution):

* `landStoreOnT`, `landWithOnT`, `landCheckedOnT` -- the resolve path;
* `landStoreOnUT`, `landWithOnUT`, `landCheckedOnUT` -- the landing path with
  the overlap-only gate;
* `headWorkspaceT` -- `workspace new --base head`, which needs the bytes only
  when `main` has several heads and a `merge-heads` is landed first;
* `runAOnT`, `runAOnFT`, `runAOnFUT`, `runARWUT` -- the dispatchers;
* `runARWUA` -- the entry: `FState.loadB` on the files' arrays, and the lists
  only as thunks (`runARWUA_eq`: `runARWU` on the files' bytes).

`refresh`, `claim` and `release` force the thunk as before: `refreshOn` reloads
the store on its own main path, so there is nothing to gain there without
changing what it computes. They are no worse than they were.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-! ## The landing path -/

/-- `landStoreOn` with the store's bytes behind a thunk. -/
def landStoreOnT (o l : Thunk Bytes) (st : FState) (files : List (List String × Bytes))
    (_dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    List Action :=
  let a1 := snapOn st files on ag it rd
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- `landStoreOnT` for a landing that also sets modes. -/
def landStoreOnTFolded (o l : Thunk Bytes) (st : FState) (files : List (List String × Bytes))
    (_dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) :
    List Action :=
  let a1 := snapOnFolded st files on ag it rd ms
  if !snapAppends a1 then a1 else
  a1 ++ (if on.isSome then
    match afterOn st a1 with
    | some (.ok st1) => mergeOn st1 cid
    | some (.error e) => [.err (e ++ "\n")]
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      Fast.run (.merge cid) d1.objs d1.log []
  else [])

/-- Nothing to fold is `landStoreOnT` itself. -/
theorem landStoreOnTFolded_nil (o l : Thunk Bytes) (st : FState) (files : List (List String × Bytes))
    (_dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnTFolded o l st files _dir ag it rd on cid [] = landStoreOnT o l st files _dir ag it rd on cid := by
  unfold landStoreOnTFolded landStoreOnT
  rw [snapOnFolded_nil]

theorem landStoreOnT_eq (o l : Thunk Bytes) (st : FState) (files : List (List String × Bytes))
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnT o l st files dir ag it rd on cid =
      landStoreOn o.get l.get st files dir ag it rd on cid := by
  unfold landStoreOnT landStoreOn
  rfl

/-- `landWithOn` through `landStoreOnT`. -/
def landWithOnT (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStoreOnT o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnT` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnTFolded (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnTFolded o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

theorem landWithOnT_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) :
    landWithOnT inp json ws o l st dir ag it rd on cid extra pr =
      landWithOn inp json ws o.get l.get st dir ag it rd on cid extra pr := by
  unfold landWithOnT landWithOn
  simp only [landStoreOnT_eq]
  try rfl

/-- `landCheckedOn` through `landWithOnT`. -/
def landCheckedOnT (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    List Action :=
  let pr := p4FilesOn st inp.files on
  let acts := landWithOnT inp json ws o l st dir ag it rd on cid extra pr
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingW st2 (preHint st st2 cid) ag it b inp.files = some cid then acts
       else failA json "internal error: a retry would not recognise this landing; nothing was changed")
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingW st3 (preHint2 st st3 cid) ag it b inp.files = some cid then acts ++ mode
        else failA json "internal error: a retry would not recognise this landing; nothing was changed"
      | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"
  | .error e => failA json s!"internal error: the landing does not load ({e}); nothing was changed"

theorem landCheckedOnT_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    landCheckedOnT inp json ws o l st dir ag it rd b on cid extra =
      landCheckedOn inp json ws o.get l.get st dir ag it rd b on cid extra := by
  unfold landCheckedOnT landCheckedOn
  simp only [landWithOnT_eq]
  try rfl

/-! ## The landing path with the overlap-only gate -/

/-- `landStoreOnU` with the store's bytes behind a thunk. -/
def landStoreOnUT (o l : Thunk Bytes) (st : FState) (P : SidePatch)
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

/-- `landStoreOnUT` for a landing that also sets modes. -/
def landStoreOnUTFolded (o l : Thunk Bytes) (st : FState) (P : SidePatch)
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

/-- Nothing to fold is `landStoreOnUT` itself. -/
theorem landStoreOnUTFolded_nil (o l : Thunk Bytes) (st : FState) (P : SidePatch)
    (files : List (List String × Bytes)) (_dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnUTFolded o l st P files _dir ag it rd on cid [] = landStoreOnUT o l st P files _dir ag it rd on cid := by
  unfold landStoreOnUTFolded landStoreOnUT
  rw [snapOnUFolded_nil]

theorem landStoreOnUT_eq (o l : Thunk Bytes) (st : FState) (P : SidePatch)
    (files : List (List String × Bytes)) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnUT o l st P files dir ag it rd on cid =
      landStoreOnU o.get l.get st P files dir ag it rd on cid := by
  unfold landStoreOnUT landStoreOnU
  rfl

/-- `landWithOnU` through `landStoreOnUT`. -/
def landWithOnUT (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (P : SidePatch) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStoreOnUT o l st P pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnUT` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnUTFolded (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (P : SidePatch) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnUTFolded o l st P pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

theorem landWithOnUT_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (P : SidePatch) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId)
    (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) :
    landWithOnUT inp json ws o l st P dir ag it rd on cid extra pr =
      landWithOnU inp json ws o.get l.get st P dir ag it rd on cid extra pr := by
  unfold landWithOnUT landWithOnU
  simp only [landStoreOnUT_eq]
  try rfl

/-- `landCheckedOnU` through `landWithOnUT`. -/
def landCheckedOnUT (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (P : SidePatch) (pr : List (List String × Bytes) × List (List String × String))
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    List Action :=
  let acts := landWithOnUT inp json ws o l st P dir ag it rd on cid extra pr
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

theorem landCheckedOnUT_eq (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (P : SidePatch) (pr : List (List String × Bytes) × List (List String × String))
    (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    landCheckedOnUT inp json ws o l st P pr dir ag it rd b on cid extra =
      landCheckedOnU inp json ws o.get l.get st P pr dir ag it rd b on cid extra := by
  unfold landCheckedOnUT landCheckedOnU
  simp only [landWithOnUT_eq]
  try rfl

/-! ## `workspace new --base head` -/

/-- `headWorkspace` with the store's bytes behind a thunk: a single-headed
`main` -- production's shape -- is a checkout of that change and needs none of
them. -/
def headWorkspaceT (inp : Input) (json : Bool) (n : String) (o l : Thunk Bytes) (st : FState) :
    List Action :=
  match st.frontier with
  | [f] => headCheckoutOf inp json n st f
  | _ => headWorkspace inp json n o.get l.get st

theorem headWorkspaceT_eq (inp : Input) (json : Bool) (n : String) (o l : Thunk Bytes)
    (st : FState) : headWorkspaceT inp json n o l st = headWorkspace inp json n o.get l.get st := by
  unfold headWorkspaceT headWorkspace
  rcases hf : st.frontier with _ | ⟨f, fs⟩
  · rfl
  · cases fs <;> rfl

/-! ## The dispatchers -/

/-- `runAOn` with the store's bytes behind a thunk. `conflicts`, `obligations`,
`status` and `workspace rm` never force it; `land`, `resolve`, `refresh`,
`claim` and `release` reach `runAOn` itself (`runAOnFT` and `runAOnFUT`
override the first two). -/
def runAOnT (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) : List Action :=
  match cmd with
  | .wsNew n at_ json =>
    if !validWsName n then failA json s!"invalid workspace name {n}" else
    if !inp.files.isEmpty || !inp.base.isEmpty then failA json s!"workspace {n} already exists" else
    (match at_ with
     | some i =>
       if st.mainSet.contains i then checkoutActs inp.now json n st (st.changeView i) (wsDir n) (.change i)
       else failA json s!"change {i} has not landed"
     | none => headWorkspaceT inp json n o l st)
  | .conflicts json => conflictsActs json st
  | .obligations json => obligationsActs json st
  | .status ws json => statusActs json ws inp st
  | cmd => runAOn cmd inp o.get l.get st

theorem runAOnT_eq (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) :
    runAOnT cmd inp o l st = runAOn cmd inp o.get l.get st := by
  cases cmd <;> simp only [runAOnT, runAOn, headWorkspaceT_eq] <;> try rfl

/-- `runAOnF` through `landCheckedOnT`. -/
def runAOnFT (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) : List Action :=
  let json := cmd.json
    match cmd with
    | .land ws ag it rd _ =>
      let dir := wsDir ws
      if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
      match Base.parse inp.base with
      | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
      | some b =>
        match priorLanding st (ag.getD (wsId ws)) it b inp.files with
        | some c => retryActs inp json (wsId ws) dir o.get l.get b c fun _ _ _ _ => ([], [], exitOk)
        | none =>
        if !(baseOn st b).2 then
          failA json "main has moved since this workspace was checked out from the head; make a new workspace"
        else
          let rd := rd ++ parseReads inp.reads
          let gr := buildReads inp st (baseOn st b).1 rd
          let fs := fieldStatus st (baseOn st b).1 inp.files
          let us := undecided st (baseOn st b).1 []
          if !us.isEmpty then failA json (undecidedMsg us) else
          landCheckedOnT inp json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
            b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))
    | .resolve ids ws it rd _ =>
      let dir := wsDir ws
      if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
      match Base.parse inp.base with
      | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
      | some b =>
        let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
        match priorLanding st (wsId ws) rit b inp.files with
        | some c => retryActs inp json (wsId ws) dir o.get l.get b c (resolveExtra inp.now (wsId ws) ids)
        | none =>
        match items st with
        | .error e => failA json e
        | .ok its =>
        match ids.find? fun id => !its.any (·.id == id) with
        | some id => failA json s!"unknown conflict {id} (see mochi conflicts)"
        | none =>
        if !(baseOn st b).2 then
          failA json "main has moved since this workspace was checked out from the head; make a new workspace"
        else
          let rd := rd ++ parseReads inp.reads
          let gr := buildReads inp st (baseOn st b).1 rd
          let fs := fieldStatus st (baseOn st b).1 inp.files
          let us := undecided st (baseOn st b).1 ids
          if !us.isEmpty then failA json (undecidedMsg us) else
          landCheckedOnT inp json (wsId ws) o l st dir (wsId ws) rit
            (rd ++ gr) b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 (resolveExtra inp.now (wsId ws) ids)))
    | cmd => runAOnT cmd inp o l st

theorem runAOnFT_eq (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) :
    runAOnFT cmd inp o l st = runAOnF cmd inp o.get l.get st := by
  cases cmd <;> simp only [runAOnFT, runAOnF, landCheckedOnT_eq, runAOnT_eq] <;> try rfl

/-- `runAOnFU` through `landCheckedOnUT`: the local client's landing. -/
def runAOnFUT (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) : List Action :=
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
          landCheckedOnUT inp json (wsId ws) o l st (sidePatch st la) pr dir (ag.getD (wsId ws)) it
            (rd ++ gr) b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))
    | cmd => runAOnFT cmd inp o l st

theorem runAOnFUT_eq (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) :
    runAOnFUT cmd inp o l st = runAOnFU cmd inp o.get l.get st := by
  cases cmd <;> simp only [runAOnFUT, runAOnFU, landCheckedOnUT_eq, runAOnFT_eq] <;> try rfl

/-! ## The entry -/

/-- `runARWU` on the loaded state, with the store's bytes behind a thunk. -/
def runARWUT (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) : List Action :=
  let cmd := ACmd.withFlagReads st inp cmd
  match retryFix cmd inp o l st with
  | some acts => acts
  | none => refreshSides cmd inp st (runAOnFUT cmd inp o l st)

theorem runARWUT_eq (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) :
    runARWUT cmd inp o l st =
      (match retryFix (ACmd.withFlagReads st inp cmd) inp o l st with
       | some acts => acts
       | none => refreshSides (ACmd.withFlagReads st inp cmd) inp st
           (runAOnFU (ACmd.withFlagReads st inp cmd) inp o.get l.get st)) := by
  unfold runARWUT
  simp only [runAOnFUT_eq]
  try rfl

/-- **The local client's agent command, from the store's two files as byte
arrays**: the state is loaded by `FState.loadB` (`loadB_eq`: `FState.load` on
their bytes), and the lists are built only if a branch forces them. -/
def runARWUA (cmd : ACmd) (inp : Input) (ob lb : ByteArray) : List Action :=
  match FState.loadB ob lb with
  | .error e => failA cmd.json e
  | .ok st => runARWUT cmd inp ⟨fun _ => ob.toList⟩ ⟨fun _ => lb.toList⟩ st

/-- **`runARWUA` is `runARWU` on the files' bytes**, so every fact about an
agent command's actions holds of it unchanged. -/
theorem runARWUA_eq (cmd : ACmd) (inp : Input) (ob lb : ByteArray) :
    runARWUA cmd inp ob lb = runARWU cmd inp ob.toList lb.toList := by
  unfold runARWUA runARWU
  rw [loadB_eq]
  cases FState.load ob.toList lb.toList with
  | error e => rfl
  | ok st => exact runARWUT_eq cmd inp ⟨fun _ => ob.toList⟩ ⟨fun _ => lb.toList⟩ st

#print axioms landStoreOnT_eq
#print axioms landWithOnT_eq
#print axioms landCheckedOnT_eq
#print axioms landStoreOnUT_eq
#print axioms landWithOnUT_eq
#print axioms landCheckedOnUT_eq
#print axioms headWorkspaceT_eq
#print axioms runAOnT_eq
#print axioms runAOnFT_eq
#print axioms runAOnFUT_eq
#print axioms runARWUT_eq
#print axioms runARWUA_eq

end Mochi.Impl.Agent
