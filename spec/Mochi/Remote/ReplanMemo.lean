import Mochi.Hot.ReplanReply
import Mochi.Hot.SnapshotMemo
import Mochi.Hot.ResolveNamed
import Mochi.Remote.ResolveC
import Mochi.Remote.RefreshCheckoutB
import Mochi.Remote.RepairGate

namespace Mochi.Remote.ReplanMemo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Forge Mochi.Forge.Json ReplanAlign

abbrev Result (α : Type) := α × Memo

def actsPlan (a : List Action) : Plan :=
  let (b, msgs) := Crash.batchOf a
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

def landWith (m : Memo) (tab : Option TabI) (inp : Input) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : Extra) (pr : WorkspaceB × List (List String × String)) : Result (List Action) :=
  let stored := SnapshotMemo.landStoreG m tab o l st pr.1 dir ag it rd on cid
  let sa := stored.1
  if !snapAppends (sa.take 3) then (noOut json sa ++ failA json (errText sa), stored.2) else
  match afterOn st sa with
  | some (.ok st2) =>
    let res := ReplanReply.reply stored.2 inp json ws dir cid extra pr.2 false
      (reportDataOnH st2 (HotIx.build st2) cid)
    (noOut json sa ++ res.1, res.2)
  | some (.error e) => (noOut json sa ++ landReplyOf inp json ws dir cid extra pr.2 false (.error e), stored.2)
  | none =>
    let d2 := (⟨o.get, l.get⟩ : Disk).performAll sa
    (noOut json sa ++ landReply inp json ws dir cid extra pr.2 false d2.objs d2.log, stored.2)

theorem landWith_eq {m : Memo} (h : Sound m) (tab : Option TabI) (inp : Input) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : Extra) (pr : WorkspaceB × List (List String × String)) :
    (landWith m tab inp json ws o l st dir ag it rd on cid extra pr).1 =
      landWithOnHKG tab inp json ws o l st dir ag it rd on cid extra pr := by
  have hm := SnapshotMemo.landStoreG_sound h tab o l st pr.1 dir ag it rd on cid
  unfold landWith landWithOnHKG
  dsimp only
  simp only [SnapshotMemo.landStoreG_eq h, ReplanReply.reply_eq hm]
  repeat first | rfl | dsimp only | (split <;> try simp_all only [ReplanReply.reply_eq hm])

theorem landWith_sound {m : Memo} (h : Sound m) (tab : Option TabI) (inp : Input) (json : Bool)
    (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (on : Option ChangeId) (cid : ChangeId)
    (extra : Extra) (pr : WorkspaceB × List (List String × String)) :
    Sound (landWith m tab inp json ws o l st dir ag it rd on cid extra pr).2 := by
  have hm := SnapshotMemo.landStoreG_sound h tab o l st pr.1 dir ag it rd on cid
  unfold landWith
  dsimp only
  repeat first | exact hm | apply ReplanReply.reply_sound hm | dsimp only | (split <;> try simp_all only)

def landChecked (m : Memo) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : Extra) : Result (List Action) :=
  let pr := p4OnB st files on
  let res := landWith m tab inp json ws o l st dir ag it rd on cid extra pr
  let acts := res.1
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then res else
  match st.extend (readLog x) (readLog y) with
  | .ok st2 =>
    let mode := modeStep st acts inp ag it
    if mode.isEmpty then
      (if priorLandingWB st2 (preHint st st2 cid) ag it b files = some cid then res
       else (failA json "internal error: a retry would not recognise this landing; nothing was changed", res.2))
    else
      match st.extend (readLog (appendedTo objFile (acts ++ mode)))
          (readLog (appendedTo logFile (acts ++ mode))) with
      | .ok st3 =>
        if priorLandingWB st3 (preHint2 st st3 cid) ag it b files = some cid then (res.1 ++ mode, res.2)
        else (failA json "internal error: a retry would not recognise this landing; nothing was changed", res.2)
      | .error e => (failA json s!"internal error: the landing does not load ({e}); nothing was changed", res.2)
  | .error e => (failA json s!"internal error: the landing does not load ({e}); nothing was changed", res.2)

theorem landChecked_eq {m : Memo} (h : Sound m) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Extra) :
    (landChecked m tab inp files json ws o l st dir ag it rd b on cid extra).1 =
      landCheckedOnHKG tab inp files json ws o l st dir ag it rd b on cid extra := by
  unfold landChecked landCheckedOnHKG
  dsimp only
  simp only [landWith_eq h]
  repeat first | rfl | dsimp only | (split <;> try simp_all only [landWith_eq h])

theorem landChecked_sound {m : Memo} (h : Sound m) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Extra) :
    Sound (landChecked m tab inp files json ws o l st dir ag it rd b on cid extra).2 := by
  unfold landChecked
  dsimp only
  repeat first | apply landWith_sound h | dsimp only | (split <;> try simp_all only)

def runLand (m : Memo) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String))
    (json : Bool) (o l : Thunk Bytes) (st : FState) : Result (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then (failA json "a workspace cannot be inside .mochi", m) else
  match Base.parse inp.base with
  | none => (failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)", m)
  | some b =>
    match priorLandingWB st (preSt st) (ag.getD (wsId ws)) it b files with
    | some c => (retryActsB inp files json (wsId ws) dir o.get l.get b c fun _ _ _ _ => ([], [], exitOk), m)
    | none =>
    if !(baseOn st b).2 then
      (failA json "main has moved since this workspace was checked out from the head; make a new workspace", m)
    else
      let rd := rd ++ parseReads inp.reads
      let gr := buildReadsB inp files st (baseOn st b).1 rd
      let fs := fieldStatusB st (baseOn st b).1 files
      let us := undecided st (baseOn st b).1 []
      if !us.isEmpty then (failA json (undecidedMsg us), m) else
      landChecked m tab inp files json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
        b (baseOn st b).1 st.nextChange
        (withBuildReads json gr (withFieldsB inp files json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk)))

theorem runLand_eq {m : Memo} (h : Sound m) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String))
    (json : Bool) (o l : Thunk Bytes) (st : FState) :
    (runLand m tab inp files ws ag it rd json o l st).1 =
      runLandHKG tab inp files ws ag it rd json o l st := by
  unfold runLand runLandHKG
  dsimp only
  repeat first | rfl | dsimp only | apply landChecked_eq h | (split <;> try simp_all only [landChecked_eq h])

theorem runLand_sound {m : Memo} (h : Sound m) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String))
    (json : Bool) (o l : Thunk Bytes) (st : FState) :
    Sound (runLand m tab inp files ws ag it rd json o l st).2 := by
  unfold runLand
  dsimp only
  repeat first | exact h | dsimp only | apply landChecked_sound h | (split <;> try simp_all only)

def resolveWith (m : Memo) (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0)
    (pr : WorkspaceB × List (List String × String)) : Result (List Action × Option FState) :=
  let stored := SnapshotMemo.landResult m st pr.1 ag it rd on cid
  let (sa, post) := stored.1
  match post with
  | none => ((landWithOnHKB inp json ws o l st dir ag it rd on cid (fun st _ c r => extra st c r) pr, none), stored.2)
  | some st2 =>
    if !snapAppends (sa.take 3) then ((noOut json sa ++ failA json (errText sa), none), stored.2) else
    let res := ReplanReply.reply stored.2 inp json ws dir cid (fun st _ c r => extra st c r) pr.2 false
      (Agent.ResolveThin.report st2 cid)
    ((noOut json sa ++ res.1,
      if (appendedTo objFile res.1).isEmpty && (appendedTo logFile res.1).isEmpty then some st2 else none), res.2)

theorem resolveWith_eq {m : Memo} (h : Sound m) (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0)
    (pr : WorkspaceB × List (List String × String)) :
    (resolveWith m inp json ws o l st dir ag it rd on cid extra pr).1 =
      Mochi.Foot.ResolveThin.withLandState inp json ws o l st dir ag it rd on cid extra pr := by
  have hm := SnapshotMemo.landResult_sound h st pr.1 ag it rd on cid
  unfold resolveWith Mochi.Foot.ResolveThin.withLandState
  dsimp only
  simp only [SnapshotMemo.landResult_eq h, ReplanReply.reply_eq hm,
    Mochi.Foot.ResolveReply.indexedReply_eq, Mochi.Foot.ResolveReply.reply_eq]
  repeat first | rfl | dsimp only | (split <;> try simp_all only [ReplanReply.reply_eq hm])

theorem resolveWith_sound {m : Memo} (h : Sound m) (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes)
    (st : FState) (dir ag it : String) (rd : List (List String))
    (on : Option ChangeId) (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0)
    (pr : WorkspaceB × List (List String × String)) :
    Sound (resolveWith m inp json ws o l st dir ag it rd on cid extra pr).2 := by
  have hm := SnapshotMemo.landResult_sound h st pr.1 ag it rd on cid
  unfold resolveWith
  dsimp only
  repeat first | exact hm | apply ReplanReply.reply_sound hm | dsimp only | (split <;> try simp_all only)

def resolveFinish (inp : Input) (files : WorkspaceB) (json : Bool)
    (st : FState) (ag it : String) (b : Base) (cid : ChangeId)
    (res : List Action × Option FState) : List Action :=
  let (acts, post) := res
  let x := appendedTo objFile acts
  let y := appendedTo logFile acts
  if x.isEmpty && y.isEmpty then acts else
  let result : Except String FState := match post with
    | some st2 => .ok st2
    | none => st.extend (readLog x) (readLog y)
  match result with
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

def resolveChecked (m : Memo) (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) : Result (List Action) :=
  let res := resolveWith m inp json ws o l st dir ag it rd on cid extra (p4OnB st files on)
  (resolveFinish inp files json st ag it b cid res.1, res.2)

theorem resolveChecked_eq {m : Memo} (h : Sound m) (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) :
    (resolveChecked m inp files json ws o l st dir ag it rd b on cid extra).1 =
      Mochi.Foot.ResolveThin.checked inp files json ws o l st dir ag it rd b on cid extra := by
  unfold resolveChecked
  dsimp only
  rw [resolveWith_eq h]
  rfl

theorem resolveChecked_sound {m : Memo} (h : Sound m) (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) :
    Sound (resolveChecked m inp files json ws o l st dir ag it rd b on cid extra).2 :=
  resolveWith_sound h inp json ws o l st dir ag it rd on cid extra _

open ResolveSelect in
def runResolve (m : Memo) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (files : WorkspaceB) (o l : Thunk Bytes) (st : FState) : Result (List Action) :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then (failA json "a workspace cannot be inside .mochi", m) else
  match Base.parse inp.base with
  | none => (failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)", m)
  | some b =>
    let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
    match priorLandingWB st (preSt st) (wsId ws) rit b files with
    | some c => (retryActsB inp files json (wsId ws) dir o.get l.get b c
        (resolveExtra inp.now (wsId ws) ids), m)
    | none =>
    let land : Unit → Result (List Action) := fun _ =>
      if !(baseOn st b).2 then
        (failA json "main has moved since this workspace was checked out from the head; make a new workspace", m)
      else
        let rd := rd ++ parseReads inp.reads
        let gr := buildReads inp files st (baseOn st b).1 rd
        let fs := fieldStatusB st (baseOn st b).1 files
        let us := undecided st (baseOn st b).1 ids
        if !us.isEmpty then (failA json (undecidedMsg us), m) else
        resolveChecked m inp files json (wsId ws) o l st dir (wsId ws) rit (rd ++ gr)
          b (baseOn st b).1 st.nextChange
          (ResolveNamed.callback inp files json gr fs.1 fs.2.1 fs.2.2 rows (mainOf st).length inp.now (wsId ws) ids)
    if idsKnownL rows (Forge.Thin.storeOfT st) ids then land () else
    match ResolveItems.items rows st with
    | .error e => (failA json e, m)
    | .ok its =>
    match ids.find? fun id => !its.any (·.id == id) with
    | some id => (failA json s!"unknown conflict {id} (see mochi conflicts)", m)
    | none => land ()

open ResolveSelect in
 theorem runResolve_eq {m : Memo} (h : Sound m) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (files : WorkspaceB) (o l : Thunk Bytes) (st : FState) :
    (runResolve m rows ids ws it rd json inp files o l st).1 =
      ResolveSelect.run rows ids ws it rd json inp files o l st := by
  unfold runResolve ResolveSelect.run
  simp only [ResolveNamed.callback_eq]
  try dsimp only
  repeat first | rfl | dsimp only | apply resolveChecked_eq h | (split <;> try simp_all only [resolveChecked_eq h])

open ResolveSelect in
 theorem runResolve_sound {m : Memo} (h : Sound m) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (files : WorkspaceB) (o l : Thunk Bytes) (st : FState) :
    Sound (runResolve m rows ids ws it rd json inp files o l st).2 := by
  unfold runResolve
  dsimp only
  repeat first | exact h | dsimp only | apply resolveChecked_sound h | (split <;> try simp_all only)

def fromActs (res : Result (List Action)) : Result Plan := (actsPlan res.1, res.2)

def baseLand (m : Memo) (tab : Option TabI) (prov : Bool) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (i : InputB) (S : SnapT) : Result Plan :=
  match S.st with
  | .ok st =>
    if prov && hotGate st then
      fromActs (runLand m tab {i.meta with now} i.files ws ag it rd j
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st)
    else (planLandGT tab prov ws ag it rd j {i.meta with now} i.files S, m)
  | .error _ => (planLandGT tab prov ws ag it rd j {i.meta with now} i.files S, m)

theorem baseLand_eq {m : Memo} (h : Sound m) (tab : Option TabI) (prov : Bool) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    (baseLand m tab prov now ws ag it rd j i S).1 =
      planLandGT tab prov ws ag it rd j {i.meta with now} i.files S := by
  unfold baseLand
  cases hs : S.st <;> dsimp only <;> (try rfl)
  split
  · unfold fromActs actsPlan planLandGT agentLandGT
    simp only [hs, runLand_eq h]
    simp_all only [↓reduceIte]
  · rfl

theorem baseLand_sound {m : Memo} (h : Sound m) (tab : Option TabI) (prov : Bool) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    Sound (baseLand m tab prov now ws ag it rd j i S).2 := by
  unfold baseLand
  cases S.st <;> dsimp only <;> (try exact h)
  split
  · apply runLand_sound h
  · exact h

def land (m : Memo) (tab : Option TabI) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) : Result Plan :=
  match S.st with
  | .error _ => baseLand m tab prov now ws ag it rd j i S
  | .ok st =>
    match retryLandKPB (prov && hotGate st) kept ws ag it rd j {i.meta with now} i.files
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts => (actsPlan acts, m)
    | none => baseLand m tab prov now ws ag it rd j i S

theorem land_eq {m : Memo} (h : Sound m) (tab : Option TabI) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    (land m tab prov kept now ws ag it rd j i S).1 =
      planLandXKGT tab prov kept now ws ag it rd j i S := by
  unfold land planLandXKGT fixPlanLandBT
  dsimp only
  try simp only [baseLand_eq h]
  repeat first | rfl | dsimp only | (split <;> try simp_all only [baseLand_eq h, actsPlan])

theorem land_sound {m : Memo} (h : Sound m) (tab : Option TabI) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    Sound (land m tab prov kept now ws ag it rd j i S).2 := by
  unfold land
  repeat first | exact h | apply baseLand_sound h | dsimp only | (split <;> try simp_all only)

def baseResolve (m : Memo) (prov : Bool) (rows : List (ChangeId × List Flag))
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (i : InputB) (S : SnapT) : Result Plan :=
  match S.st with
  | .ok st =>
    if prov && hotGate st then
      fromActs (runResolve m rows ids ws it rd j {i.meta with now} i.files
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st)
    else (planResolveC prov rows ids ws it rd j {i.meta with now} i.files S.st
      ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩, m)
  | .error _ => (planResolveC prov rows ids ws it rd j {i.meta with now} i.files S.st
      ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩, m)

theorem baseResolve_eq {m : Memo} (h : Sound m) (prov : Bool) (rows : List (ChangeId × List Flag))
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    (baseResolve m prov rows now ids ws it rd j i S).1 =
      planResolveC prov rows ids ws it rd j {i.meta with now} i.files S.st
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ := by
  unfold baseResolve
  cases hs : S.st <;> dsimp only <;> (try rfl)
  split
  · unfold fromActs actsPlan planResolveC agentResolveC
    simp only [hs, runResolve_eq h]
    simp_all only [↓reduceIte]
  · rfl

theorem baseResolve_sound {m : Memo} (h : Sound m) (prov : Bool) (rows : List (ChangeId × List Flag))
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    Sound (baseResolve m prov rows now ids ws it rd j i S).2 := by
  unfold baseResolve
  cases S.st <;> dsimp only <;> (try exact h)
  split
  · apply runResolve_sound h
  · exact h

def resolve (m : Memo) (prov : Bool) (rows : List (ChangeId × List Flag)) (kept : Option PreK)
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (i : InputB) (S : SnapT) : Result Plan :=
  match S.st with
  | .error _ => baseResolve m prov rows now ids ws it rd j i S
  | .ok st =>
    match retryResolveKPB (prov && hotGate st) rows kept ids ws it rd j {i.meta with now} i.files
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts => (actsPlan acts, m)
    | none => baseResolve m prov rows now ids ws it rd j i S

theorem resolve_eq {m : Memo} (h : Sound m) (prov : Bool) (rows : List (ChangeId × List Flag)) (kept : Option PreK)
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    (resolve m prov rows kept now ids ws it rd j i S).1 =
      planResolveXKCT prov rows kept now ids ws it rd j i S := by
  unfold resolve planResolveXKCT fixPlanResolveB
  dsimp only
  try simp only [baseResolve_eq h]
  repeat first | rfl | dsimp only | (split <;> try simp_all only [baseResolve_eq h, actsPlan])

theorem resolve_sound {m : Memo} (h : Sound m) (prov : Bool) (rows : List (ChangeId × List Flag)) (kept : Option PreK)
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    Sound (resolve m prov rows kept now ids ws it rd j i S).2 := by
  unfold resolve
  repeat first | exact h | apply baseResolve_sound h | dsimp only | (split <;> try simp_all only)

def mk (m : Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Result Plan :=
  match req with
  | .agent (.land ws ag it rd j) i => land m tab prov kept now ws ag it rd j i S
  | .agent (.resolve ids ws it rd j) i =>
    match rows with
    | some rs => resolve m prov rs kept now ids ws it rd j i S
    | none => (mkOfResolveCT prov rows kept tab now req S, m)
  | _ => (mkOfResolveCT prov rows kept tab now req S, m)

theorem mk_eq {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    (mk m prov rows kept tab now req S).1 = mkOfResolveCT prov rows kept tab now req S := by
  cases req with
  | agent cmd i =>
    cases cmd <;> simp only [mk, mkOfResolveCT, mkOfGT, land_eq h, resolve_eq h]
    all_goals first | rfl | (cases rows <;> simp only [resolve_eq h] <;> rfl)
  | other r => rfl

theorem mk_sound {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    Sound (mk m prov rows kept tab now req S).2 := by
  cases req with
  | agent cmd i =>
    cases cmd <;> dsimp only [mk] <;> first
      | exact h
      | apply land_sound h
      | (cases rows <;> first | exact h | apply resolve_sound h)
  | other r => exact h

def guarded (m : Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Result Plan :=
  let res := mk m prov rows kept tab now req S
  (RepairGate.guardB req S res.1, res.2)

theorem guarded_eq {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    (guarded m prov rows kept tab now req S).1 =
      RepairGate.guardB req S (mkOfResolveCT prov rows kept tab now req S) := by
  simp only [guarded, mk_eq h]

theorem guarded_sound {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    Sound (guarded m prov rows kept tab now req S).2 := mk_sound h prov rows kept tab now req S

/-- Any number of committed landings may intervene. Validation uses their actual
resulting snapshot, and retained analysis still gives the full planner's value. -/
theorem after_landings_eq {m : Memo} (h : Sound m) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (tab : Option TabI)
    (now : Nat) (req : ReqB) (S : SnapT) (committed : List Plan) :
    (guarded m prov rows kept tab now req (committed.foldl SnapT.after S)).1 =
      RepairGate.guardB req (committed.foldl SnapT.after S)
        (mkOfResolveCT prov rows kept tab now req (committed.foldl SnapT.after S)) :=
  guarded_eq h prov rows kept tab now req _

/-- The resumed value enters the same existing WAL machine state as a full plan.
The shell checks the same published/current snapshot relationship as before. -/
theorem wait_eq {m : Memo} (h : Sound m) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (tab : Option TabI)
    (now : Nat) (req : ReqB) {S : SnapT} {s : DStateT}
    (hs : planSnapT s = some S) :
    waitStep (dNextT (fun _ _ _ => (guarded m prov rows kept tab now req S).1) s) (now, req) =
      waitStep (dNextT (fun n r snap => RepairGate.guardB r snap
        (mkOfResolveCT prov rows kept tab n r snap)) s) (now, req) := by
  rw [guarded_eq h]
  exact waitStep_const (mk := fun n r snap => RepairGate.guardB r snap
    (mkOfResolveCT prov rows kept tab n r snap)) hs now req

#print axioms guarded_eq
#print axioms guarded_sound
#print axioms after_landings_eq
#print axioms wait_eq
end Mochi.Remote.ReplanMemo
