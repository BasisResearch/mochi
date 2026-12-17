import Mochi.Remote.PlanXK
import Mochi.Hot.RefreshR
import Mochi.Hot.LandHB
import Mochi.Remote.ReqDecB
import Mochi.Remote.DaemonR
import Mochi.Remote.IntakeB

/-!
# The daemon's plan for a landing over byte-array files (C27-S3)

`planOnXKPB` takes the request as `decodeReqB` reads it (`ReqB`: an agent's
files as slices of the request) and plans a landing with the files as byte
arrays on the hot path (`runLandHKB`, the retry check `retryLandKPB`); every
other request, and a landing off the hot path, is planned as before on the
request read as lists. `planOnXKPB_eq`: it is the daemon's plan (`mkOf`) of the
request the byte arrays stand for (`ReqB.toReq`), on every snapshot.
-/

namespace Mochi.Impl.Agent

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- `retryFieldsW` with the files as byte arrays. -/
def retryFieldsWB (inp : Input) (files : WorkspaceB) (json : Bool) (pre : Option FState) (b : Base)
    (rd : List (List String)) (extra : Extra) : Extra :=
  match pre with
  | none => extra
  | some st0 =>
    let on := (baseOn st0 b).1
    let rd := rd ++ parseReads inp.reads
    let gr := buildReadsB inp files st0 on rd
    let fs := fieldStatusB st0 on files
    withBuildReads json gr (withFieldsB inp files json fs.1 fs.2.1 fs.2.2 extra)

theorem retryFieldsWB_eq (inp : Input) (files : WorkspaceB) (json : Bool) (pre : Option FState) (b : Base)
    (rd : List (List String)) (extra : Extra) :
    retryFieldsWB inp files json pre b rd extra = retryFieldsW { inp with files := files.toW } json pre b rd extra := by
  unfold retryFieldsWB retryFieldsW
  cases pre with
  | none => rfl
  | some st0 => simp only [buildReadsB_eq, fieldStatusB_eq, withFieldsB_eq]

theorem landReplyOfO_files (inp : Input) (F : List (List String × Bytes)) (json : Bool) (ws dir : String)
    (cid : ChangeId) (extra : Extra) (dr : List (List String × String)) (rf : Bool)
    (r : Except String (FState × Change R × Report)) :
    landReplyOfO { inp with files := F } json ws dir cid extra dr rf r = landReplyOfO inp json ws dir cid extra dr rf r := rfl

/-- `retryActsHW` with the files as byte arrays. -/
def retryActsHWB (pre : ChangeId → Option FState) (inp : Input) (files : WorkspaceB) (json : Bool) (ws dir : String)
    (o l : Bytes) (st : FState) (b : Base) (c : ChangeId) (extraH extra : Extra) : List Action :=
  if (storePrefix o l c).2 == l then
    (if json then [] else match b with
      | .change _ => [say s!"change {c} submitted\n", say s!"change {c} landed\n"]
      | .head _ => [say s!"change {c} landed\n"]) ++
    landReplyOfO inp json ws dir c extraH (p4DroppedB st pre files b c) true
      (reportDataOnH st (HotIx.build st) c)
  else retryActsB inp files json ws dir o l b c extra

theorem retryActsHWB_eq (pre : ChangeId → Option FState) (inp : Input) (files : WorkspaceB) (json : Bool)
    (ws dir : String) (o l : Bytes) (st : FState) (b : Base) (c : ChangeId) (extraH extra : Extra) :
    retryActsHWB pre inp files json ws dir o l st b c extraH extra =
      retryActsHW pre { inp with files := files.toW } json ws dir o l st b c extraH extra := by
  unfold retryActsHWB retryActsHW
  simp only [p4DroppedB_eq, retryActsB_eq, landReplyOfO_files]
  rfl

/-- `retryFixKP`'s landing with the files as byte arrays (off the hot path, on the files as lists). -/
def retryLandKPB (hot : Bool) (kept : Option PreK) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (o l : Thunk Bytes) (st : FState) :
    Option (List Action) :=
  if !hot then retryFix (.land ws ag it rd j) { inp with files := files.toW } o l st else
  let pre := preKH kept st
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    (priorLandingWB st pre (ag.getD (wsId ws)) it b files).map fun c =>
      let ex := retryFieldsWB inp files j (preK kept o l c) b rd fun _ _ _ _ => ([], [], exitOk)
      retryActsHWB pre inp files j (wsId ws) dir o.get l.get st b c ex ex

theorem retryLandKPB_eq (hot : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB)
    (o l : Thunk Bytes) (st : FState) :
    retryLandKPB hot kept ws ag it rd j inp files o l st =
      retryFixKP hot rows kept (.land ws ag it rd j) { inp with files := files.toW } o l st := by
  cases hot with
  | false => simp only [retryLandKPB, retryFixKP, Bool.not_false, ↓reduceIte]
  | true =>
    simp only [retryLandKPB, retryFixKP, Bool.not_true, Bool.false_eq_true, ↓reduceIte, priorLandingWB_eq,
      retryFieldsWB_eq, retryActsHWB_eq, ACmd.json]
    rfl

/-- The land branch of the dispatch: the hot landing or the plain one. -/
theorem runAOnGRR_land (hot : Bool) (rows : List (ChangeId × List Flag)) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (j : Bool) (inp : Input) (o l : Thunk Bytes) (st : FState) :
    runAOnGRR hot rows (.land ws ag it rd j) inp o l st =
      if hot then runAOnHK (.land ws ag it rd j) inp o l st else runAOnFK (.land ws ag it rd j) inp o l st := by
  cases hot <;> simp only [runAOnGRR, runAOnGRK, runAOnGIK, runAOnGHK, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte]

theorem runAOnGHK_land (hot : Bool) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (j : Bool) (inp : Input) (o l : Thunk Bytes) (st : FState) :
    runAOnGHK hot (.land ws ag it rd j) inp o l st =
      if hot then runAOnHK (.land ws ag it rd j) inp o l st else runAOnFK (.land ws ag it rd j) inp o l st := by
  cases hot <;> simp only [runAOnGHK, Bool.false_eq_true, ↓reduceIte]

end Mochi.Impl.Agent

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

/-- An agent's input without its files (they travel as byte arrays beside it). -/
def InputB.meta (i : InputB) : Input :=
  { files := [], base := bl i.base, reads := bl i.reads, pinned := bl i.pinned, modes := i.modes,
    facts := bl i.facts, wsFacts := bl i.wsFacts, mark := i.mark, imports := bl i.imports, now := i.now }

theorem InputB.meta_files (i : InputB) (now : Nat) :
    { { i.meta with now := now } with files := WorkspaceB.toW i.files } = { i.toInput with now := now } := by
  simp [InputB.meta, InputB.toInput, WorkspaceB.toW, bl, BA.toList_data]

/-- The landing's actions on a snapshot, with the files as byte arrays on the hot path. -/
def agentLandB (prov : Bool) (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) (S : SnapB) : List Action :=
  match S.st with
  | .error e => failA j e
  | .ok st =>
    if prov && hotGate st then runLandHKB inp files ws ag it rd j ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st
    else runAOnFK (.land ws ag it rd j) { inp with files := files.toW } ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st

theorem agentLandB_BRR (prov : Bool) (rows : List (ChangeId × List Flag)) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapB) :
    agentLandB prov ws ag it rd j inp files S = agentOnBRR prov rows (.land ws ag it rd j) { inp with files := files.toW } S := by
  unfold agentLandB agentOnBRR
  cases S.st with
  | error e => rfl
  | ok st =>
    simp only [runAOnGRR_land, runLandHKB_eq]

theorem agentLandB_BH (prov : Bool) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapB) :
    agentLandB prov ws ag it rd j inp files S = agentOnBH prov (.land ws ag it rd j) { inp with files := files.toW } S := by
  unfold agentLandB agentOnBH
  cases S.st with
  | error e => rfl
  | ok st =>
    simp only [runAOnGHK_land, runLandHKB_eq]

/-- The plain plan of a landing, with the files as byte arrays (`planOnBRR`'s and `planOnBH`'s). -/
def planLandB (prov : Bool) (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) (S : SnapB) : Plan :=
  let (b, msgs) := Crash.batchOf (agentLandB prov ws ag it rd j inp files S)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

/-- `fixPlanKP` for a landing, with the files as byte arrays. -/
def fixPlanLandB (prov : Bool) (kept : Option PreK) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapB) (p0 : Unit → Plan) : Plan :=
  match S.st with
  | .error _ => p0 ()
  | .ok st =>
    match retryLandKPB (prov && hotGate st) kept ws ag it rd j inp files ⟨fun _ => S.o.toList⟩
        ⟨fun _ => S.l.toList⟩ st with
    | some acts =>
      let (b, msgs) := Crash.batchOf acts
      ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
    | none => p0 ()

/-- **The daemon's landing plan over byte arrays**: the retry check, else the plain plan. -/
def planLandXKB (prov : Bool) (kept : Option PreK) (now : Nat) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapB) : Plan :=
  let inp : Input := { i.meta with now := now }
  fixPlanLandB prov kept ws ag it rd j inp i.files S fun _ => planLandB prov ws ag it rd j inp i.files S

theorem fixPlanLandB_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (inp : Input)
    (files : WorkspaceB) (S : SnapB) (p0 : Unit → Plan) :
    fixPlanLandB prov kept ws ag it rd j inp files S p0 =
      fixPlanKP prov rows kept (.land ws ag it rd j) { inp with files := files.toW } S p0 := by
  unfold fixPlanLandB fixPlanKP
  cases S.st with
  | error e => rfl
  | ok st =>
    simp only [retryLandKPB_eq (rows := rows)]
    cases retryFixKP (prov && hotGate st) rows kept (.land ws ag it rd j) { inp with files := files.toW }
      ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts => rfl
    | none =>
      dsimp only
      obtain ⟨b, sv, r⟩ := p0 ()
      cases r <;> rfl

/-- **On the table's plan** (`planOnBRR`): the daemon's plan of the request the byte arrays stand for. -/
theorem planLandXKB_BRR (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (rows' : List (ChangeId × List Flag))
    (kept : Option PreK) (now : Nat) (ws : String) (ag : Option String) (it : String) (rd : List (List String))
    (j : Bool) (i : InputB) (S : SnapB) :
    planLandXKB prov kept now ws ag it rd j i S =
      planOnXKP prov rows kept (planOnBRR prov rows') now (.agent (.land ws ag it rd j) i.toInput) S := by
  unfold planLandXKB planOnXKP
  rw [fixPlanLandB_eq (rows := rows), InputB.meta_files]
  congr 1
  funext _
  unfold planLandB planOnBRR
  rw [agentLandB_BRR (rows := rows'), InputB.meta_files]

/-- **On the plain plan** (`planOnBH`, no table): the same. -/
theorem planLandXKB_BH (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (now : Nat) (ws : String) (ag : Option String) (it : String) (rd : List (List String))
    (j : Bool) (i : InputB) (S : SnapB) :
    planLandXKB prov kept now ws ag it rd j i S =
      planOnXKP prov rows kept (planOnBH prov) now (.agent (.land ws ag it rd j) i.toInput) S := by
  unfold planLandXKB planOnXKP
  rw [fixPlanLandB_eq (rows := rows), InputB.meta_files]
  congr 1
  funext _
  unfold planLandB planOnBH
  rw [agentLandB_BH, InputB.meta_files]

/-- A request with its files left out, for what reads only its command (its kind, the
cap's refusal, whether it reads the flags table). -/
def ReqB.light : ReqB → Req
  | .agent c i => .agent c i.meta
  | .other r => r

theorem ReqB.light_cmd (r : ReqB) :
    (match r.light with | .agent c _ => some c | _ => none) =
      (match r.toReq with | .agent c _ => some c | _ => none) := by
  cases r with
  | agent c i => rfl
  | other r => rfl

/-- **The daemon's planner over `ReqB` requests**: a landing on the byte-array path
(`planLandXKB`), any other request as `planOnXKP` plans it. -/
def mkOfB (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (now : Nat) :
    ReqB → SnapB → Plan
  | .agent (.land ws ag it rd j) i, S => planLandXKB prov kept now ws ag it rd j i S
  | r, S => match rows with
    | some rs => planOnXKP prov (some rs) kept (planOnBRR prov rs) now r.toReq S
    | none => planOnXKP prov none kept (planOnBH prov) now r.toReq S

theorem mkOfB_some (prov : Bool) (rs : List (ChangeId × List Flag)) (kept : Option PreK) (now : Nat)
    (r : ReqB) (S : SnapB) :
    mkOfB prov (some rs) kept now r S = planOnXKP prov (some rs) kept (planOnBRR prov rs) now r.toReq S := by
  unfold mkOfB
  split
  · exact planLandXKB_BRR prov (some rs) rs kept now _ _ _ _ _ _ S
  · rfl

theorem mkOfB_none (prov : Bool) (kept : Option PreK) (now : Nat) (r : ReqB) (S : SnapB) :
    mkOfB prov none kept now r S = planOnXKP prov none kept (planOnBH prov) now r.toReq S := by
  unfold mkOfB
  split
  · exact planLandXKB_BH prov none kept now _ _ _ _ _ _ S
  · rfl

/-- A thunk of a byte array's list: its closure holds the array only. -/
@[noinline] def thunkL (b : ByteArray) : Thunk Bytes := ⟨fun _ => b.toList⟩

/-- `PreK.ofSnap`, holding only the snapshot's log, not the snapshot (whose objects
the next snapshot copies when it extends them). -/
def PreK.ofSnapL (S0 : SnapB) (b : Crash.Batch) : Option PreK :=
  match S0.st with
  | .ok st0 => some ⟨st0, thunkL S0.l, b.objs, b.recs⟩
  | .error _ => none

theorem PreK.ofSnapL_eq (S0 : SnapB) (b : Crash.Batch) : PreK.ofSnapL S0 b = PreK.ofSnap S0 b := rfl

end Mochi.Remote
