import Mochi.Remote.ResolveB
import Mochi.Hot.ResolveS

/-! Combine array resolve planning with the named stale-item shortcut. The
complete planner is equal to the existing planner on every input. -/
namespace Mochi.Impl.Agent.ResolveSelect
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent
open Mochi.Forge Mochi.Forge.Json

def items (ids : List String) (rows : List (ChangeId × List Flag)) (st : FState) : Except String (List Item) :=
  if staleOnlyL ids rows then itemsL ids rows st else ResolveItems.items rows st

theorem extraOf_eq (now : Nat) (ws : String) (ids : List String)
    (rows : List (ChangeId × List Flag)) (st : FState) (c : Change R) :
    resolveExtraOf now ws ids (items ids rows st) c =
      resolveExtraOf now ws ids (ResolveItems.items rows st) c := by
  unfold items
  split
  · rename_i h
    obtain ⟨its, h1, h2⟩ := itemsL_filter st h
    rw [ResolveItems.items_eq, h1, h2, resolveExtraOf_filter]
  · rfl

def extra (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) : Extra :=
  fun st _ c _ => resolveExtraOf now ws ids (items ids (Agent.ResolveThin.extendRows st m rows) st) c

theorem extra_eq (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    extra rows m now ws ids = ResolveItems.extra rows m now ws ids := by
  funext st S c r
  exact extraOf_eq now ws ids _ st c

def callback (inp : Input) (files : WorkspaceB) (json : Bool) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    Mochi.Foot.ResolveReply.Extra0 :=
  fun st c r => (withBuildReads json gr (withFieldsB inp files json fc un mg
    (extra rows m now ws ids))) st [] c r

theorem callback_eq (inp : Input) (files : WorkspaceB) (json : Bool) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    callback inp files json gr fc un mg rows m now ws ids =
      resolveCallback inp files json gr fc un mg rows m now ws ids := by
  unfold callback resolveCallback
  rw [extra_eq]

theorem callback_thin (inp : Input) (files : WorkspaceB) (json : Bool) (gr : List (List String))
    (fc : List (List String × List (Fields.Key × Option Fields.Val × Option Fields.Val)))
    (un : List (List String)) (mg : List (List String × String))
    (rows : List (ChangeId × List Flag)) (m now : Nat) (ws : String) (ids : List String) :
    Mochi.Foot.ResolveThin.ExtraThin (callback inp files json gr fc un mg rows m now ws ids) := by
  rw [callback_eq]
  exact resolveCallback_thin inp files json gr fc un mg rows m now ws ids

/-- Share main's live-file list across all array workspace build roots. -/
def buildReads (inp : Input) (files : WorkspaceB) (st : FState) (on : Option ChangeId)
    (rd : List (List String)) : List (List String) :=
  let v := match on with | some n => st.changeView n | none => st.headView
  let fo := liveOfV v
  replacedReads (v.get treePath).treeOps.toList (st.headView.get treePath).treeOps.toList (fileAtL v fo) (wsLinesB files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (builtRootsB (fileAtL v fo) files) rd

/-- The same plan with one shared path/content cache per view. -/
def buildReadsM (inp : Input) (files : WorkspaceB) (st : FState) (on : Option ChangeId)
    (rd : List (List String)) : List (List String) :=
  let v := match on with | some n => st.changeView n | none => st.headView
  let vc := fileCache v
  replacedReads (v.get treePath).treeOps.toList (st.headView.get treePath).treeOps.toList vc.lookup (wsLinesB files) ++
  if inp.imports.isEmpty then [] else
  graphReads (parseGraph inp.imports) (builtRootsB vc.lookup files) rd

@[csimp] theorem buildReads_eq_M : @buildReads = @buildReadsM := by
  funext inp files st on rd
  unfold buildReadsM buildReads
  simp only [fileCache_lookup, fileAtL_eq] <;> rfl


theorem buildReads_eq (inp : Input) (files : WorkspaceB) (st : FState) (on : Option ChangeId)
    (rd : List (List String)) : buildReads inp files st on rd = buildReadsB inp files st on rd := by
  unfold buildReads buildReadsB
  simp only [fileAtL_eq]
  cases on <;> rfl

def run (rows : List (ChangeId × List Flag)) (ids : List String)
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
    let land : Unit → List Action := fun _ =>
      if !(baseOn st b).2 then
        failA json "main has moved since this workspace was checked out from the head; make a new workspace"
      else
        let rd := rd ++ parseReads inp.reads
        let gr := buildReads inp files st (baseOn st b).1 rd
        let fs := fieldStatusB st (baseOn st b).1 files
        let us := undecided st (baseOn st b).1 ids
        if !us.isEmpty then failA json (undecidedMsg us) else
        Mochi.Foot.ResolveThin.checked inp files json (wsId ws) o l st dir (wsId ws) rit (rd ++ gr)
          b (baseOn st b).1 st.nextChange
          (callback inp files json gr fs.1 fs.2.1 fs.2.2 rows (mainOf st).length inp.now (wsId ws) ids)
    if idsKnownL rows (Forge.Thin.storeOfT st) ids then land () else
    match ResolveItems.items rows st with
    | .error e => failA json e
    | .ok its =>
    match ids.find? fun id => !its.any (·.id == id) with
    | some id => failA json s!"unknown conflict {id} (see mochi conflicts)"
    | none => land ()

theorem run_eq (rows : List (ChangeId × List Flag)) (ids : List String)
    (ws it : String) (rd : List (List String)) (json : Bool) (inp : Input)
    (files : WorkspaceB) (o l : Thunk Bytes) (st : FState) :
    run rows ids ws it rd json inp files o l st =
      runResolveHKB rows ids ws it rd json inp files o l st := by
  unfold run runResolveHKB
  simp only [callback_eq, buildReads_eq]
  by_cases hd : (splitPath (wsDir ws)).contains ".mochi" = true
  · simp only [hd, ite_true]
  · simp only [hd, Bool.false_eq_true, ite_false]
    cases Base.parse inp.base with
    | none => rfl
    | some b =>
      simp only []
      cases priorLandingWB st (preSt st) (wsId ws)
          ((if it.isEmpty then "" else it ++ "; ") ++ "resolve " ++ " ".intercalate ids) b files with
      | some c => rfl
      | none =>
        simp only []
        by_cases hk : idsKnownL rows (Forge.Thin.storeOfT st) ids = true
        · obtain ⟨its, h1, h2⟩ := itemsC_known hk
          simp only [hk, ite_true, ResolveItems.items_eq, h1, h2]
        · simp only [hk, Bool.false_eq_true, ite_false]
          rfl

end Mochi.Impl.Agent.ResolveSelect

namespace Mochi.Remote
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def agentResolveC (prov : Bool) (rows : List (ChangeId × List Flag))
    (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) (state : Except String FState)
    (o l : Thunk Bytes) : List Action :=
  match state with
  | .error e => failA j e
  | .ok st =>
    if prov && hotGate st then ResolveSelect.run rows ids ws it rd j inp files o l st
    else runAOnGRR (prov && hotGate st) rows (.resolve ids ws it rd j)
      { inp with files := files.toW } o l st

theorem agentResolveC_eq : @agentResolveC = @agentResolveB := by
  funext prov rows ids ws it rd j inp files state o l
  unfold agentResolveC agentResolveB
  cases state <;> simp only [ResolveSelect.run_eq]

def planResolveC (prov : Bool) (rows : List (ChangeId × List Flag))
    (ids : List String) (ws it : String) (rd : List (List String)) (j : Bool)
    (inp : Input) (files : WorkspaceB) (state : Except String FState)
    (o l : Thunk Bytes) : Plan :=
  let (b, msgs) := Crash.batchOf (agentResolveC prov rows ids ws it rd j inp files state o l)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

theorem planResolveC_eq : @planResolveC = @planResolveB := by
  funext prov rows ids ws it rd j inp files state o l
  unfold planResolveC planResolveB
  rw [agentResolveC_eq]

def planResolveXKCT (prov : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (now : Nat) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) : Plan :=
  let inp : Input := { i.meta with now := now }
  let o : Thunk Bytes := ⟨fun _ => S.bytes.toList⟩
  let l : Thunk Bytes := ⟨fun _ => S.l.toList⟩
  fixPlanResolveB prov rows kept ids ws it rd j inp i.files S.st o l fun _ =>
    planResolveC prov rows ids ws it rd j inp i.files S.st o l

theorem planResolveXKCT_eq (prov : Bool) (rows : List (ChangeId × List Flag))
    (kept : Option PreK) (now : Nat) (ids : List String) (ws it : String)
    (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) :
    planResolveXKCT prov rows kept now ids ws it rd j i S =
      planResolveXKBT prov rows kept now ids ws it rd j i S := by
  unfold planResolveXKCT planResolveXKBT
  rw [planResolveC_eq]

def mkOfResolveCT (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) : ReqB → SnapT → Plan
  | .agent (.resolve ids ws it rd j) i, S =>
    match rows with
    | some rs => planResolveXKCT prov rs kept now ids ws it rd j i S
    | none => mkOfGT prov rows kept tab now (.agent (.resolve ids ws it rd j) i) S
  | r, S => mkOfGT prov rows kept tab now r S

theorem mkOfResolveCT_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (r : ReqB) (S : SnapT) :
    mkOfResolveCT prov rows kept tab now r S = mkOfGT prov rows kept tab now r S := by
  rw [← mkOfResolveT_eq prov rows kept tab now r S]
  unfold mkOfResolveCT mkOfResolveT
  simp only [planResolveXKCT_eq]
  rfl

#print axioms mkOfResolveCT_eq
#print axioms planResolveXKCT_eq
end Mochi.Remote
