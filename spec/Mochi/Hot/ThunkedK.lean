import Mochi.Remote.DaemonB

/-!
# C27 E2: the daemon's planning with the store bytes forced only where used

The planning functions take the store files `o`, `l` but read them only on a
few branches: a retried landing's reply (`retryActs`), `claim`/`release`
(`noteWith`), and the fallbacks taken when the store actions do not just
append (`afterOn` is `none`). The `K` copies below take them as `Thunk Bytes`
and force them only on those branches, so the daemon can plan from an array
snapshot (`SnapB`) without building the lists. Each copy, given
`Thunk.pure o` and `Thunk.pure l`, is the function it copies (`*K_eq`).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- `runAOn` for the commands `runAOnF` passes on: the bytes are forced only for
`workspace new` on the head, `claim`, `release`, `refresh` (and `land`, `resolve`,
which `runAOnF` handles itself); the others do not
read them (`runAOnRest_eq`). -/
def runAOnRest (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) : List Action :=
  match cmd with
  | .wsNew _ none _ | .wsView .. | .claim .. | .release .. | .refresh .. | .land .. | .resolve .. =>
    runAOn cmd inp o.get l.get st
  | _ => runAOn cmd inp [] [] st

theorem runAOnRest_eq (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) :
    runAOnRest cmd inp (Thunk.pure o) (Thunk.pure l) st = runAOn cmd inp o l st := by
  cases cmd with
  | wsNew n at_ j => cases at_ <;> rfl
  | _ => rfl

def landStoreOnK (o l : Thunk Bytes) (st : FState) (files : List (List String × Bytes)) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) : List Action :=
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

/-- `landStoreOnK` for a landing that also sets modes. -/
def landStoreOnKFolded (o l : Thunk Bytes) (st : FState) (files : List (List String × Bytes)) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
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

/-- Nothing to fold is `landStoreOnK` itself. -/
theorem landStoreOnKFolded_nil (o l : Thunk Bytes) (st : FState) (files : List (List String × Bytes)) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnKFolded o l st files dir ag it rd on cid [] = landStoreOnK o l st files dir ag it rd on cid := by
  unfold landStoreOnKFolded landStoreOnK
  rw [snapOnFolded_nil]

def landWithOnK (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStoreOnK o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnK` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnKFolded (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnKFolded o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (reportDataOn st2 cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

def landCheckedOnK (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let pr := p4FilesOn st inp.files on
  let acts := landWithOnK inp json ws o l st dir ag it rd on cid extra pr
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

def landWithOnHK (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) : List Action :=
  let sa := landStoreOnK o l st pr.1 dir ag it rd on cid
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

/-- `landWithOnHK` for a landing that also sets modes: its store part is the
folded change, so the whole landing is one numbered change. -/
def landWithOnHKFolded (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat)
    (pr : List (List String × Bytes) × List (List String × String)) (ms : List (Tree.Inode × Tree.Parent × Tree.Name × Tree.Kind)) : List Action :=
  let sa := landStoreOnKFolded o l st pr.1 dir ag it rd on cid ms
  if !snapAppends (sa.take 3) then noOut json sa ++ failA json (errText sa) else
  match afterOn st sa with
  | some (.ok st2) => noOut json sa ++ landReplyOfO inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
  | some (.error e) => noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log

def landCheckedOnHK (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) : List Action :=
  let pr := p4FilesOn st inp.files on
  let acts := landWithOnHK inp json ws o l st dir ag it rd on cid extra pr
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

def runAOnFK (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) : List Action :=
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
          landCheckedOnK inp json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
            b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))
    | .resolve ids ws it rd _ =>
      let dir := wsDir ws
      if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
      match Base.parse inp.base with
      | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
      | some b =>
        let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
        -- a retry first: the conflicts it resolved may be gone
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
          landCheckedOnK inp json (wsId ws) o l st dir (wsId ws) rit
            (rd ++ gr) b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 (resolveExtra inp.now (wsId ws) ids)))
    | cmd => runAOnRest cmd inp o l st


def runAOnHK (cmd : ACmd) (inp : Input) (o l : Thunk Bytes) (st : FState) : List Action :=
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
          landCheckedOnHK inp json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
            b (baseOn st b).1 st.nextChange
            (withBuildReads json gr (withFields inp json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))
    | cmd => runAOnFK cmd inp o l st

def headWorkspaceOnK (inp : Input) (json : Bool) (n : String) (o l : Thunk Bytes) (st : FState) : List Action :=
  match st.frontier with
  | [f] => headCheckoutOf inp json n st f
  | _ =>
    let cid := st.nextChange
    let a1 := mergeHeadsOn st n "merge heads"
    if !snapAppends a1 then failA json (errText a1) else
    match afterOn st a1 with
    | some (.ok st1) => mergeThen json a1 (checkoutActs inp.now json n st1 (st1.changeView cid) (wsDir n) (.change cid))
    | some (.error e) => failA json e
    | none =>
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      match FState.load d1.objs d1.log with
      | .error e => failA json e
      | .ok st1 => mergeThen json a1 (checkoutActs inp.now json n st1 (st1.changeView cid) (wsDir n) (.change cid))

/-- `headViewOn` with the store's bytes behind thunks (C27-R-view-plan-cost): the view's
merge comes from the loaded state, so the bytes are forced only on the fallback. -/
def headViewOnK (inp : Input) (json : Bool) (n : String) (o l : Thunk Bytes) (st : FState) : List Action :=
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
      let d1 := (⟨o.get, l.get⟩ : Disk).performAll a1
      match FState.load d1.objs d1.log with
      | .error e => failA json e
      | .ok st1 => checkoutMark inp.now json n st1 (st1.changeView cid) (wsDir n) (viewMarker st.frontier)

def reportAfterK (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (o l : Thunk Bytes) (st : FState) (sa : List Action) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  match afterOn st sa with
  | some (.ok st2) => rep st2 cid
  | some (.error e) => .error e
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    reportData d2.objs d2.log cid


/-! ## Each copy, on forced thunks, is the function it copies -/

theorem landStoreOnK_eq (o l : Bytes) (st : FState) (files : List (List String × Bytes)) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) :
    landStoreOnK (Thunk.pure o) (Thunk.pure l) st files dir ag it rd on cid = landStoreOn o l st files dir ag it rd on cid := by
  rfl

theorem landWithOnK_eq (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) (pr : List (List String × Bytes) × List (List String × String)) :
    landWithOnK inp json ws (Thunk.pure o) (Thunk.pure l) st dir ag it rd on cid extra pr = landWithOn inp json ws o l st dir ag it rd on cid extra pr := by
  rfl

theorem landCheckedOnK_eq (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    landCheckedOnK inp json ws (Thunk.pure o) (Thunk.pure l) st dir ag it rd b on cid extra = landCheckedOn inp json ws o l st dir ag it rd b on cid extra := by
  rfl

theorem landWithOnHK_eq (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String) (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId) (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) (pr : List (List String × Bytes) × List (List String × String)) :
    landWithOnHK inp json ws (Thunk.pure o) (Thunk.pure l) st dir ag it rd on cid extra pr = landWithOnH inp json ws o l st dir ag it rd on cid extra pr := by
  rfl

theorem landCheckedOnHK_eq (inp : Input) (json : Bool) (ws : String) (o l : Bytes) (st : FState) (dir ag it : String) (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : FState → List (Change R) → Change R → Report → List Action × List (String × J) × Nat) :
    landCheckedOnHK inp json ws (Thunk.pure o) (Thunk.pure l) st dir ag it rd b on cid extra = landCheckedOnH inp json ws o l st dir ag it rd b on cid extra := by
  rfl

theorem runAOnFK_eq (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) :
    runAOnFK cmd inp (Thunk.pure o) (Thunk.pure l) st = runAOnF cmd inp o l st := by
  cases cmd <;> first | rfl | simp only [runAOnFK, runAOnF, runAOnRest_eq]

theorem runAOnHK_eq (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) :
    runAOnHK cmd inp (Thunk.pure o) (Thunk.pure l) st = runAOnH cmd inp o l st := by
  cases cmd <;> first | rfl | simp only [runAOnHK, runAOnH, runAOnFK_eq]

theorem headWorkspaceOnK_eq (inp : Input) (json : Bool) (n : String) (o l : Bytes) (st : FState) :
    headWorkspaceOnK inp json n (Thunk.pure o) (Thunk.pure l) st = headWorkspaceOn inp json n o l st := by
  rfl

theorem headViewOnK_eq (inp : Input) (json : Bool) (n : String) (o l : Bytes) (st : FState) :
    headViewOnK inp json n (Thunk.pure o) (Thunk.pure l) st = headViewOn inp json n o l st := by
  rfl

theorem reportAfterK_eq (rep : FState → ChangeId → Except String (FState × Change R × Report)) (o l : Bytes) (st : FState) (sa : List Action) (cid : ChangeId) :
    reportAfterK rep (Thunk.pure o) (Thunk.pure l) st sa cid = reportAfter rep o l st sa cid := by
  rfl

end Mochi.Impl.Agent
