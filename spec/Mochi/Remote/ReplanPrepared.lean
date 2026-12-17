import Mochi.Remote.ReplanDelta
import Mochi.Remote.LandPostShared
import Mochi.Hot.ResolveContext

namespace Mochi.Remote.ReplanPrepared
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Forge Mochi.Forge.Json ReplanAlign
open ReplanMemo (actsPlan)
open ReplanDelta
abbrev Result (α : Type) := α × Memo

abbrev FieldStatus := List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
  List (List String) × List (List String × String)
structure Readers where
  fieldStatus : FState → Option ChangeId → WorkspaceB → FieldStatus
  undecided : FState → Option ChangeId → List String → List (Nat × List String)
  p4 : FState → WorkspaceB → Option ChangeId → WorkspaceB × List (List String × String)
structure Good (p : Readers) : Prop where
  fields : ∀ st on files, p.fieldStatus st on files = fieldStatusB st on files
  undecided : ∀ st on named, p.undecided st on named = Agent.undecided st on named
  p4 : ∀ st files on, p.p4 st files on = p4OnB st files on


def landChecked (prep : Readers) (m : Memo) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (extra : Mochi.Foot.ResolveReply.Extra0) : Result (List Action) :=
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

theorem landChecked_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) (he : Mochi.Foot.ResolveThin.ExtraThin extra) :
    (landChecked prep m tab inp files json ws o l st dir ag it rd b on cid extra).1 =
      landCheckedOnHKG tab inp files json ws o l st dir ag it rd b on cid (fun st _ c r => extra st c r) := by
  unfold landChecked landCheckedOnHKG
  simp only [hp.p4]
  try dsimp only
  simp only [landWith_eq h tab inp json ws o l st dir ag it rd on cid extra he]
  repeat first | rfl | dsimp only | (split <;> try simp_all only [landWith_eq h tab inp json ws o l st dir ag it rd on cid extra he])

theorem landChecked_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) :
    Sound (landChecked prep m tab inp files json ws o l st dir ag it rd b on cid extra).2 := by
  unfold landChecked
  dsimp only
  repeat first | apply landWith_sound h | dsimp only | (split <;> try simp_all only)

def runLand (prep : Readers) (m : Memo) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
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
      let fs := prep.fieldStatus st (baseOn st b).1 files
      let us := prep.undecided st (baseOn st b).1 []
      if !us.isEmpty then (failA json (undecidedMsg us), m) else
      landChecked prep m tab inp files json (wsId ws) o l st dir (ag.getD (wsId ws)) it (rd ++ gr)
        b (baseOn st b).1 st.nextChange
        (landExtra inp files json gr fs)

theorem landCheckedExtra_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) (dir ag it : String)
    (rd : List (List String)) (b : Base) (on : Option ChangeId) (cid : ChangeId)
    (gr : List (List String)) (fs : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)) ×
      List (List String) × List (List String × String)) :
    (landChecked prep m tab inp files json ws o l st dir ag it rd b on cid (landExtra inp files json gr fs)).1 =
    landCheckedOnHKG tab inp files json ws o l st dir ag it rd b on cid
      (withBuildReads json gr (withFieldsB inp files json fs.1 fs.2.1 fs.2.2 fun _ _ _ _ => ([], [], exitOk))) := by
  rw [landChecked_eq prep hp h tab inp files json ws o l st dir ag it rd b on cid _ (landExtra_thin inp files json gr fs)]
  rfl

theorem runLand_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String))
    (json : Bool) (o l : Thunk Bytes) (st : FState) :
    (runLand prep m tab inp files ws ag it rd json o l st).1 =
      runLandHKG tab inp files ws ag it rd json o l st := by
  unfold runLand runLandHKG
  simp only [hp.fields, hp.undecided]
  try dsimp only
  repeat first | rfl | dsimp only | apply landCheckedExtra_eq prep hp h |
    (split <;> try simp_all only [landCheckedExtra_eq prep hp h])

theorem runLand_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI) (inp : Input) (files : WorkspaceB)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String))
    (json : Bool) (o l : Thunk Bytes) (st : FState) :
    Sound (runLand prep m tab inp files ws ag it rd json o l st).2 := by
  unfold runLand
  dsimp only
  repeat first | exact h | dsimp only | apply landChecked_sound prep hp h | (split <;> try simp_all only)


def resolveChecked (prep : Readers) (m : Memo) (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) : Result (List Action) :=
  let res := resolveWith m inp json ws o l st dir ag it rd on cid extra (prep.p4 st files on)
  (resolveFinish inp files json st ag it b cid res.1, res.2)

theorem resolveChecked_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) :
    (resolveChecked prep m inp files json ws o l st dir ag it rd b on cid extra).1 =
      Mochi.Foot.ResolveThin.checked inp files json ws o l st dir ag it rd b on cid extra := by
  unfold resolveChecked
  dsimp only
  rw [hp.p4, resolveWith_eq h]
  rfl

theorem resolveChecked_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String)
    (o l : Thunk Bytes) (st : FState) (dir ag it : String) (rd : List (List String))
    (b : Base) (on : Option ChangeId) (cid : ChangeId) (extra : Mochi.Foot.ResolveReply.Extra0) :
    Sound (resolveChecked prep m inp files json ws o l st dir ag it rd b on cid extra).2 :=
  resolveWith_sound h inp json ws o l st dir ag it rd on cid extra _

open ResolveSelect in
def runResolve (prep : Readers) (m : Memo) (rows : List (ChangeId × List Flag)) (ids : List String)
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
    let finishLand : Unit → Result (List Action) := fun _ =>
      if !(baseOn st b).2 then
        (failA json "main has moved since this workspace was checked out from the head; make a new workspace", m)
      else
        let rd := rd ++ parseReads inp.reads
        let gr := buildReads inp files st (baseOn st b).1 rd
        let fs := prep.fieldStatus st (baseOn st b).1 files
        let us := prep.undecided st (baseOn st b).1 ids
        if !us.isEmpty then (failA json (undecidedMsg us), m) else
        resolveChecked prep m inp files json (wsId ws) o l st dir (wsId ws) rit (rd ++ gr)
          b (baseOn st b).1 st.nextChange
          (ResolveNamed.callback inp files json gr fs.1 fs.2.1 fs.2.2 rows (mainOf st).length inp.now (wsId ws) ids)
    if idsKnownL rows (Forge.Thin.storeOfT st) ids then finishLand () else
    match ResolveItems.items rows st with
    | .error e => (failA json e, m)
    | .ok its =>
    match ids.find? fun id => !its.any (·.id == id) with
    | some id => (failA json s!"unknown conflict {id} (see mochi conflicts)", m)
    | none => finishLand ()

open ResolveSelect in
 theorem runResolve_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (files : WorkspaceB) (o l : Thunk Bytes) (st : FState) :
    (runResolve prep m rows ids ws it rd json inp files o l st).1 =
      ResolveSelect.run rows ids ws it rd json inp files o l st := by
  unfold runResolve ResolveSelect.run
  simp only [hp.fields, hp.undecided]
  simp only [ResolveNamed.callback_eq]
  try dsimp only
  repeat first | rfl | dsimp only | apply resolveChecked_eq prep hp h | (split <;> try simp_all only [resolveChecked_eq prep hp h])

open ResolveSelect in
 theorem runResolve_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (files : WorkspaceB) (o l : Thunk Bytes) (st : FState) :
    Sound (runResolve prep m rows ids ws it rd json inp files o l st).2 := by
  unfold runResolve
  dsimp only
  repeat first | exact h | dsimp only | apply resolveChecked_sound prep hp h | (split <;> try simp_all only)


open ResolveSelect in
/-- Check only the named items; do not render every historical flagged landing. -/
def runResolveSelected (prep : Readers) (m : Memo) (rows : List (ChangeId × List Flag)) (ids : List String)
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
    let finishLand : Unit → Result (List Action) := fun _ =>
      if !(baseOn st b).2 then
        (failA json "main has moved since this workspace was checked out from the head; make a new workspace", m)
      else
        let rd := rd ++ parseReads inp.reads
        let gr := buildReads inp files st (baseOn st b).1 rd
        let fs := prep.fieldStatus st (baseOn st b).1 files
        let us := prep.undecided st (baseOn st b).1 ids
        if !us.isEmpty then (failA json (undecidedMsg us), m) else
        resolveChecked prep m inp files json (wsId ws) o l st dir (wsId ws) rit (rd ++ gr)
          b (baseOn st b).1 st.nextChange
          (ResolveContext.callback inp files json gr fs.1 fs.2.1 fs.2.2 rows (mainOf st).length inp.now (wsId ws) ids)
    if idsKnownL rows (Forge.Thin.storeOfT st) ids then finishLand () else
    ResolveContext.validate ids (ResolveContext.items ids rows st)
      (fun e => (failA json e, m)) finishLand

/-- Preserve both the actions and the retained memo, including every refusal. -/
@[csimp] theorem runResolve_eq_selected : @runResolve = @runResolveSelected := by
  funext prep m rows ids ws it rd json inp files o l st
  unfold runResolveSelected runResolve
  by_cases hd : (splitPath (wsDir ws)).contains ".mochi" = true
  · simp only [hd, ite_true]
  · simp only [hd, Bool.false_eq_true, ite_false]
    cases hb : Base.parse inp.base with
    | none => rfl
    | some b =>
      dsimp only
      cases hp : priorLandingWB st (preSt st) (wsId ws)
          ((if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids) b files with
      | some c => rfl
      | none =>
        dsimp only
        simp only [ResolveContext.callback_eq]
        by_cases hk : idsKnownL rows (Forge.Thin.storeOfT st) ids = true
        · simp only [hk, ite_true]
        · simp only [hk, Bool.false_eq_true, ite_false]
          rw [ResolveContext.validate_eq]
          rfl

#print axioms runResolve_eq_selected


def baseLand (prep : Readers) (m : Memo) (tab : Option TabI) (prov : Bool) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (i : InputB) (S : SnapT) : Result Plan :=
  match S.st with
  | .ok st =>
    if prov && hotGate st then
      fromActs (runLand prep m tab {i.meta with now} i.files ws ag it rd j
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st)
    else (planLandGT tab prov ws ag it rd j {i.meta with now} i.files S, m)
  | .error _ => (planLandGT tab prov ws ag it rd j {i.meta with now} i.files S, m)

theorem baseLand_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI) (prov : Bool) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    (baseLand prep m tab prov now ws ag it rd j i S).1 =
      planLandGT tab prov ws ag it rd j {i.meta with now} i.files S := by
  unfold baseLand
  cases hs : S.st <;> dsimp only <;> (try rfl)
  split
  · unfold fromActs actsPlan planLandGT agentLandGT
    simp only [hs, runLand_eq prep hp h]
    simp_all only [↓reduceIte]
  · rfl

theorem baseLand_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI) (prov : Bool) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    Sound (baseLand prep m tab prov now ws ag it rd j i S).2 := by
  unfold baseLand
  cases S.st <;> dsimp only <;> (try exact h)
  split
  · apply runLand_sound prep hp h
  · exact h

def land (prep : Readers) (m : Memo) (tab : Option TabI) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) : Result Plan :=
  match S.st with
  | .error _ => baseLand prep m tab prov now ws ag it rd j i S
  | .ok st =>
    match retryLandKPB (prov && hotGate st) kept ws ag it rd j {i.meta with now} i.files
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts => (actsPlan acts, m)
    | none => baseLand prep m tab prov now ws ag it rd j i S

theorem land_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    (land prep m tab prov kept now ws ag it rd j i S).1 =
      planLandXKGT tab prov kept now ws ag it rd j i S := by
  unfold land planLandXKGT fixPlanLandBT
  dsimp only
  try simp only [baseLand_eq prep hp h]
  repeat first | rfl | dsimp only | (split <;> try simp_all only [baseLand_eq prep hp h, actsPlan])

theorem land_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (tab : Option TabI) (prov : Bool) (kept : Option PreK)
    (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    Sound (land prep m tab prov kept now ws ag it rd j i S).2 := by
  unfold land
  repeat first | exact h | apply baseLand_sound prep hp h | dsimp only | (split <;> try simp_all only)


def baseResolve (prep : Readers) (m : Memo) (prov : Bool) (rows : List (ChangeId × List Flag))
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (i : InputB) (S : SnapT) : Result Plan :=
  match S.st with
  | .ok st =>
    if prov && hotGate st then
      fromActs (runResolve prep m rows ids ws it rd j {i.meta with now} i.files
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st)
    else (planResolveC prov rows ids ws it rd j {i.meta with now} i.files S.st
      ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩, m)
  | .error _ => (planResolveC prov rows ids ws it rd j {i.meta with now} i.files S.st
      ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩, m)

theorem baseResolve_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (prov : Bool) (rows : List (ChangeId × List Flag))
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    (baseResolve prep m prov rows now ids ws it rd j i S).1 =
      planResolveC prov rows ids ws it rd j {i.meta with now} i.files S.st
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ := by
  unfold baseResolve
  cases hs : S.st <;> dsimp only <;> (try rfl)
  split
  · unfold fromActs actsPlan planResolveC agentResolveC
    simp only [hs, runResolve_eq prep hp h]
    simp_all only [↓reduceIte]
  · rfl

theorem baseResolve_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (prov : Bool) (rows : List (ChangeId × List Flag))
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    Sound (baseResolve prep m prov rows now ids ws it rd j i S).2 := by
  unfold baseResolve
  cases S.st <;> dsimp only <;> (try exact h)
  split
  · apply runResolve_sound prep hp h
  · exact h

def resolve (prep : Readers) (m : Memo) (prov : Bool) (rows : List (ChangeId × List Flag)) (kept : Option PreK)
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (i : InputB) (S : SnapT) : Result Plan :=
  match S.st with
  | .error _ => baseResolve prep m prov rows now ids ws it rd j i S
  | .ok st =>
    match retryResolveKPB (prov && hotGate st) rows kept ids ws it rd j {i.meta with now} i.files
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts => (actsPlan acts, m)
    | none => baseResolve prep m prov rows now ids ws it rd j i S

theorem resolve_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (prov : Bool) (rows : List (ChangeId × List Flag)) (kept : Option PreK)
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    (resolve prep m prov rows kept now ids ws it rd j i S).1 =
      planResolveXKCT prov rows kept now ids ws it rd j i S := by
  unfold resolve planResolveXKCT fixPlanResolveB
  dsimp only
  try simp only [baseResolve_eq prep hp h]
  repeat first | rfl | dsimp only | (split <;> try simp_all only [baseResolve_eq prep hp h, actsPlan])

theorem resolve_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (prov : Bool) (rows : List (ChangeId × List Flag)) (kept : Option PreK)
    (now : Nat) (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    Sound (resolve prep m prov rows kept now ids ws it rd j i S).2 := by
  unfold resolve
  repeat first | exact h | apply baseResolve_sound prep hp h | dsimp only | (split <;> try simp_all only)


def mk (prep : Readers) (m : Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Result Plan :=
  match req with
  | .agent (.land ws ag it rd j) i => land prep m tab prov kept now ws ag it rd j i S
  | .agent (.resolve ids ws it rd j) i =>
    match rows with
    | some rs => resolve prep m prov rs kept now ids ws it rd j i S
    | none => ReplanMemo.mk m prov rows kept tab now req S
  | _ => ReplanMemo.mk m prov rows kept tab now req S

theorem mk_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    (mk prep m prov rows kept tab now req S).1 = mkOfResolveCT prov rows kept tab now req S := by
  cases req with
  | agent cmd i =>
    cases cmd <;> first | apply ReplanMemo.mk_eq h | apply land_eq prep hp h |
      (cases rows <;> first | apply ReplanMemo.mk_eq h | apply resolve_eq prep hp h)
  | other r => exact ReplanMemo.mk_eq h prov rows kept tab now _ S

theorem mk_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    Sound (mk prep m prov rows kept tab now req S).2 := by
  cases req with
  | agent cmd i =>
    cases cmd <;> first | apply ReplanMemo.mk_sound h | apply land_sound prep hp h |
      (cases rows <;> first | apply ReplanMemo.mk_sound h | apply resolve_sound prep hp h)
  | other r => exact ReplanMemo.mk_sound h prov rows kept tab now _ S

def guarded (prep : Readers) (m : Memo) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Result Plan :=
  let res := mk prep m prov rows kept tab now req S
  (RepairGate.guardB req S res.1, res.2)

theorem guarded_eq (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    (guarded prep m prov rows kept tab now req S).1 =
      RepairGate.guardB req S (mkOfResolveCT prov rows kept tab now req S) := by
  simp only [guarded, mk_eq prep hp h]

theorem guarded_sound (prep : Readers) (hp : Good prep) {m : Memo} (h : Sound m) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) :
    Sound (guarded prep m prov rows kept tab now req S).2 := mk_sound prep hp h prov rows kept tab now req S

#print axioms guarded_eq
#print axioms guarded_sound
end Mochi.Remote.ReplanPrepared
