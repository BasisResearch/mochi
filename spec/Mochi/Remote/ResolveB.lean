import Mochi.Remote.PlanT
import Mochi.Hot.ResolvePost
import Mochi.Hot.ResolveItems
import Mochi.Foot.ResolveReply
import Mochi.Foot.ResolveThin
import Mochi.Impl.Agent.ResolveReads

/-! Resolve planning with array workspace bytes. Old definitions and
statements are unchanged, including every error and retry branch. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def resolveCallback (inp : Input) (files : WorkspaceB) (json : Bool)
    (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    Mochi.Foot.ResolveReply.Extra0 :=
  fun st c r =>
    (withBuildReads json gr (withFieldsB inp files json fc un mg
      (ResolveItems.extra rows m now ws ids))) st [] c r

theorem resolveCallback_thin (inp : Input) (files : WorkspaceB) (json : Bool)
    (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    Mochi.Foot.ResolveThin.ExtraThin (resolveCallback inp files json gr fc un mg rows m now ws ids) := by
  intro st c r
  rfl

def retryCallback (inp : Input) (files : WorkspaceB) (json : Bool) (pk : Option FState)
    (b : Base) (rd : List (List String)) (rows : List (ChangeId × List Flag))
    (now : Nat) (ws : String) (ids : List String) : Mochi.Foot.ResolveReply.Extra0 :=
  fun st c r => (retryFieldsWB inp files json pk b rd (ResolveItems.retryExtra rows now ws ids)) st [] c r

theorem retryCallback_thin (inp : Input) (files : WorkspaceB) (json : Bool) (pk : Option FState)
    (b : Base) (rd : List (List String)) (rows : List (ChangeId × List Flag))
    (now : Nat) (ws : String) (ids : List String) :
    Mochi.Foot.ResolveThin.ExtraThin (retryCallback inp files json pk b rd rows now ws ids) := by
  cases pk <;> intro st c r <;> rfl

def runResolveHKB (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (files : WorkspaceB) (o l : Thunk Bytes) (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some b =>
    let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
    match priorLandingWB st (preSt st) (wsId ws) rit b files with
    | some c => retryActsB inp files json (wsId ws) dir o.get l.get b c
        (resolveExtra inp.now (wsId ws) ids)
    | none =>
    match ResolveItems.items rows st with
    | .error e => failA json e
    | .ok its =>
    match ids.find? fun id => !its.any (·.id == id) with
    | some id => failA json s!"unknown conflict {id} (see mochi conflicts)"
    | none =>
    if !(baseOn st b).2 then
      failA json "main has moved since this workspace was checked out from the head; make a new workspace"
    else
      let rd := rd ++ parseReads inp.reads
      let gr := buildReadsB inp files st (baseOn st b).1 rd
      let fs := fieldStatusB st (baseOn st b).1 files
      let us := undecided st (baseOn st b).1 ids
      if !us.isEmpty then failA json (undecidedMsg us) else
      Mochi.Foot.ResolveThin.checked inp files json (wsId ws) o l st dir (wsId ws) rit (rd ++ gr)
        b (baseOn st b).1 st.nextChange
        (resolveCallback inp files json gr fs.1 fs.2.1 fs.2.2 rows (mainOf st).length inp.now (wsId ws) ids)

theorem runResolveHKB_eq (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (files : WorkspaceB) (o l : Thunk Bytes) (st : FState) :
    runResolveHKB rows ids ws it rd json inp files o l st =
      runAOnGRR true rows (.resolve ids ws it rd json)
        { inp with files := files.toW } o l st := by
  unfold runResolveHKB runAOnGRR runAOnGRK
  simp only [Mochi.Foot.ResolveThin.checked_eq, resolveCallback_thin]
  unfold resolveCallback
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ACmd.json,
    priorLandingWB_eq, priorLanding, buildReadsB_eq, fieldStatusB_eq,
    Mochi.Foot.ResolveReply.checkedState_eq, Mochi.Foot.ResolveReply.checked_eq,
    ResolvePost.checked_eq, ResolveItems.items_eq, ResolveItems.extra_eq,
    ResolveReach.resolveExtra_eq, landCheckedOnHKB_eq, retryActsB_eq, withFieldsB_eq]
  rfl

/-- The retry boundary reads the log alone. -/
def resolvePrefixLog (l : Bytes) (c : ChangeId) : Bytes := (storePrefix [] l c).2

theorem resolvePrefixLog_eq (o l : Bytes) (c : ChangeId) :
    resolvePrefixLog l c = (storePrefix o l c).2 := by
  unfold resolvePrefixLog storePrefix
  dsimp only
  split <;> rfl

/-- A latest-landing retry does not force the object-byte thunk. -/
def retryResolveActs (pre : ChangeId → Option FState) (inp : Input) (files : WorkspaceB)
    (json : Bool) (ws dir : String) (o l : Thunk Bytes) (st : FState)
    (b : Base) (c : ChangeId) (extraH extra : Extra) : List Action :=
  if resolvePrefixLog l.get c == l.get then
    (if json then [] else match b with
      | .change _ => [say s!"change {c} submitted\n", say s!"change {c} landed\n"]
      | .head _ => [say s!"change {c} landed\n"]) ++
    landReplyOfO inp json ws dir c extraH (p4DroppedB st pre files b c) true
      (reportDataOnH st (HotIx.build st) c)
  else retryActsB inp files json ws dir o.get l.get b c extra

theorem retryResolveActs_eq (pre : ChangeId → Option FState) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws dir : String) (o l : Thunk Bytes)
    (st : FState) (b : Base) (c : ChangeId) (extraH extra : Extra) :
    retryResolveActs pre inp files json ws dir o l st b c extraH extra =
      retryActsHWB pre inp files json ws dir o.get l.get st b c extraH extra := by
  unfold retryResolveActs retryActsHWB
  rw [resolvePrefixLog_eq o.get]
  rfl

/-- P5's read-based reply on a cached retry. The historical fallback keeps
its original store-sensitive callback. -/
def retryResolveActsRead (pre : ChangeId → Option FState) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws dir : String) (o l : Thunk Bytes)
    (st : FState) (b : Base) (c : ChangeId)
    (extraH : Mochi.Foot.ResolveReply.Extra0) (extra : Extra) : List Action :=
  if resolvePrefixLog l.get c == l.get then
    (if json then [] else match b with
      | .change _ => [say s!"change {c} submitted\n", say s!"change {c} landed\n"]
      | .head _ => [say s!"change {c} landed\n"]) ++
    Mochi.Foot.ResolveReply.indexedReply inp json ws dir c extraH (p4DroppedB st pre files b c) true
      (ResolveReach.report st (HotIx.build st) c)
  else retryActsB inp files json ws dir o.get l.get b c extra

theorem retryResolveActsRead_eq (pre : ChangeId → Option FState) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws dir : String) (o l : Thunk Bytes)
    (st : FState) (b : Base) (c : ChangeId)
    (extraH : Mochi.Foot.ResolveReply.Extra0) (extra : Extra) :
    retryResolveActsRead pre inp files json ws dir o l st b c extraH extra =
      retryResolveActs pre inp files json ws dir o l st b c (fun st _ c r => extraH st c r) extra := by
  unfold retryResolveActsRead retryResolveActs
  simp only [Mochi.Foot.ResolveReply.indexedReply_eq,
    Mochi.Foot.ResolveReply.reply_eq, ResolveReach.report_eq]

def retryResolveActsThin (pre : ChangeId → Option FState) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws dir : String) (o l : Thunk Bytes)
    (st : FState) (b : Base) (c : ChangeId)
    (extraH : Mochi.Foot.ResolveReply.Extra0) (extra : Extra) : List Action :=
  if resolvePrefixLog l.get c == l.get then
    (if json then [] else match b with
      | .change _ => [say s!"change {c} submitted\n", say s!"change {c} landed\n"]
      | .head _ => [say s!"change {c} landed\n"]) ++
    Mochi.Foot.ResolveReply.indexedReply inp json ws dir c extraH (p4DroppedB st pre files b c) true
      (Agent.ResolveThin.report st c)
  else retryActsB inp files json ws dir o.get l.get b c extra

theorem retryResolveActsThin_eq (pre : ChangeId → Option FState) (inp : Input)
    (files : WorkspaceB) (json : Bool) (ws dir : String) (o l : Thunk Bytes)
    (st : FState) (b : Base) (c : ChangeId)
    (extraH : Mochi.Foot.ResolveReply.Extra0) (extra : Extra)
    (hx : Mochi.Foot.ResolveThin.ExtraThin extraH) :
    retryResolveActsThin pre inp files json ws dir o l st b c extraH extra =
      retryResolveActsRead pre inp files json ws dir o l st b c extraH extra := by
  unfold retryResolveActsThin retryResolveActsRead
  simp only [Mochi.Foot.ResolveThin.indexed_report_eq inp json ws dir c extraH hx]

theorem retryResolveFields_free (inp : Input) (files : WorkspaceB) (json : Bool)
    (pk : Option FState) (b : Base) (rd : List (List String))
    (rows : List (ChangeId × List Flag)) (now : Nat) (ws : String) (ids : List String) :
    (fun st (_ : List (Change R)) c r =>
      (retryFieldsWB inp files json pk b rd (resolveExtraR rows now ws ids)) st [] c r) =
      retryFieldsWB inp files json pk b rd (resolveExtraR rows now ws ids) := by
  cases pk <;> rfl

def retryResolveKPB (hot : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB)
    (o l : Thunk Bytes) (st : FState) : Option (List Action) :=
  if !hot then retryFix (.resolve ids ws it rd j) { inp with files := files.toW } o l st else
  let pre := preKH kept st
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then none else
  match Base.parse inp.base with
  | none => none
  | some b =>
    let rit := (if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids
    (priorLandingWB st pre (wsId ws) rit b files).map fun c =>
      let pk := preK kept o l c
      retryResolveActsThin pre inp files j (wsId ws) dir o l st b c
        (retryCallback inp files j pk b rd rows inp.now (wsId ws) ids)
        (retryFieldsWB inp files j pk b rd (resolveExtra inp.now (wsId ws) ids))

theorem retryResolveKPB_eq (hot : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB)
    (o l : Thunk Bytes) (st : FState) :
    retryResolveKPB hot rows kept ids ws it rd j inp files o l st =
      retryFixKP hot (some rows) kept (.resolve ids ws it rd j)
        { inp with files := files.toW } o l st := by
  cases hot with
  | false => simp only [retryResolveKPB, retryFixKP, Bool.not_false, ↓reduceIte]
  | true =>
    simp only [retryResolveKPB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [retryResolveActsThin_eq, retryCallback_thin]
    unfold retryCallback
    simp only [retryResolveKPB, retryFixKP, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, priorLandingWB_eq, retryResolveActsRead_eq, retryResolveActs_eq, retryActsHWB_eq,
      ResolveItems.retryExtra_eq, retryResolveFields_free, ACmd.json]
    simp only [retryFieldsWB_eq]
    rfl
end Mochi.Impl.Agent

namespace Mochi.Remote
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def agentResolveB (prov : Bool) (rows : List (ChangeId × List Flag))
    (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) (state : Except String FState)
    (o l : Thunk Bytes) : List Action :=
  match state with
  | .error e => failA j e
  | .ok st =>
    if prov && hotGate st then runResolveHKB rows ids ws it rd j inp files o l st
    else runAOnGRR (prov && hotGate st) rows (.resolve ids ws it rd j)
      { inp with files := files.toW } o l st

theorem agentResolveB_eq (prov : Bool) (rows : List (ChangeId × List Flag))
    (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) (S : SnapB) :
    agentResolveB prov rows ids ws it rd j inp files S.st
        ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ =
      agentOnBRR prov rows (.resolve ids ws it rd j) { inp with files := files.toW } S := by
  unfold agentResolveB agentOnBRR
  cases S.st with
  | error e => rfl
  | ok st =>
    by_cases hh : (prov && hotGate st) = true
    · simp only [hh, ↓reduceIte, runResolveHKB_eq]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]

def planResolveB (prov : Bool) (rows : List (ChangeId × List Flag))
    (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) (state : Except String FState)
    (o l : Thunk Bytes) : Plan :=
  let (b, msgs) := Crash.batchOf (agentResolveB prov rows ids ws it rd j inp files state o l)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

def fixPlanResolveB (prov : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB)
    (state : Except String FState) (o l : Thunk Bytes) (p0 : Unit → Plan) : Plan :=
  match state with
  | .error _ => p0 ()
  | .ok st =>
    match retryResolveKPB (prov && hotGate st) rows kept ids ws it rd j inp files o l st with
    | some acts =>
      let (b, msgs) := Crash.batchOf acts
      ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
    | none => p0 ()

theorem fixPlanResolveB_eq (prov : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB)
    (S : SnapB) (p0 : Unit → Plan) :
    fixPlanResolveB prov rows kept ids ws it rd j inp files S.st
        ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ p0 =
      fixPlanKP prov (some rows) kept (.resolve ids ws it rd j)
        { inp with files := files.toW } S p0 := by
  unfold fixPlanResolveB fixPlanKP
  cases S.st with
  | error e => rfl
  | ok st =>
    simp only [retryResolveKPB_eq]
    cases retryFixKP (prov && hotGate st) (some rows) kept (.resolve ids ws it rd j)
      { inp with files := files.toW } ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts => rfl
    | none =>
      dsimp only
      obtain ⟨b, sv, r⟩ := p0 ()
      cases r <;> rfl

/-- Complete resolve planner for the daemon's array snapshot. -/
def planResolveXKB (prov : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (now : Nat) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapB) : Plan :=
  let inp : Input := { i.meta with now := now }
  let o : Thunk Bytes := ⟨fun _ => S.o.toList⟩
  let l : Thunk Bytes := ⟨fun _ => S.l.toList⟩
  fixPlanResolveB prov rows kept ids ws it rd j inp i.files S.st o l fun _ =>
    planResolveB prov rows ids ws it rd j inp i.files S.st o l

/-- Unconditional refinement: no collision, state, or cache premises. -/
theorem planResolveXKB_eq (prov : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (now : Nat) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapB) :
    planResolveXKB prov rows kept now ids ws it rd j i S =
      planOnXKP prov (some rows) kept (planOnBRR prov rows) now
        (.agent (.resolve ids ws it rd j) i.toInput) S := by
  unfold planResolveXKB planOnXKP
  rw [fixPlanResolveB_eq, InputB.meta_files]
  congr 1
  funext _
  unfold planResolveB planOnBRR
  rw [agentResolveB_eq, InputB.meta_files]

/-- Same planner on the lazy-object snapshot, without forcing its objects. -/
def planResolveXKBT (prov : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (now : Nat) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) : Plan :=
  let inp : Input := { i.meta with now := now }
  let o : Thunk Bytes := ⟨fun _ => S.bytes.toList⟩
  let l : Thunk Bytes := ⟨fun _ => S.l.toList⟩
  fixPlanResolveB prov rows kept ids ws it rd j inp i.files S.st o l fun _ =>
    planResolveB prov rows ids ws it rd j inp i.files S.st o l

theorem planResolveXKBT_eq (prov : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (now : Nat) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    planResolveXKBT prov rows kept now ids ws it rd j i S =
      planOnXKPT prov (some rows) kept (planOnBRRT prov rows) now
        (.agent (.resolve ids ws it rd j) i.toInput) S := by
  rw [planOnXKPT_eq prov (some rows) kept (planOnBRRT_eq prov rows)]
  exact planResolveXKB_eq prov rows kept now ids ws it rd j i S.ofT

/-- The daemon may enrich resolves without converting workspace bytes to
lists: the command enrichment reads only the metadata's recorded reads. -/
theorem withFlagReads_meta (st : FState) (i : InputB) (cmd : ACmd) :
    ACmd.withFlagReads st i.meta cmd = ACmd.withFlagReads st i.toInput cmd := by
  cases cmd <;> rfl

/-- Dispatch only the resolve request with an available flags table onto the
array path. Every other request keeps the previous dispatch. -/
def mkOfResolveT (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) : ReqB → SnapT → Plan
  | .agent (.resolve ids ws it rd j) i, S =>
    match rows with
    | some rs => planResolveXKBT prov rs kept now ids ws it rd j i S
    | none => mkOfGT prov rows kept tab now (.agent (.resolve ids ws it rd j) i) S
  | r, S => mkOfGT prov rows kept tab now r S

theorem mkOfResolveT_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (r : ReqB) (S : SnapT) :
    mkOfResolveT prov rows kept tab now r S = mkOfGT prov rows kept tab now r S := by
  unfold mkOfResolveT
  split
  · cases rows with
    | none => rfl
    | some rs => exact planResolveXKBT_eq prov rs kept now _ _ _ _ _ _ S
  · rfl

#print axioms planResolveXKB_eq
#print axioms planResolveXKBT_eq
#print axioms mkOfResolveT_eq
#print axioms retryResolveActs_eq
end Mochi.Remote
