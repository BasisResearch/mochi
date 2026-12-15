import Mochi.Hot.RefreshCheckoutB
import Mochi.Hot.RefreshUndecided
import Mochi.Remote.ResolveC

/-! The loaded refresh request enters the byte-array path before ReqB.toReq.
Other requests and non-hot/no-table fallbacks keep the previous planner. -/
namespace Mochi.Impl.Agent
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

def refreshActsCheckoutB (rows : List (ChangeId × List Flag))
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (und : ChangeId → List (Nat × List String)) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some (.head _) => failA json "refresh needs a workspace based on a landed change; make a new workspace"
  | some (.change n) =>
    if !st.mainSet.contains n then failA json s!"change {n} has not landed" else
    match st.frontier with
    | [h] => refreshOnCheckoutB rows rep inp files json ws o l st und n h
    | _ =>
      refreshMergeOnRK rows rep { inp with files := files.toW } json ws o l st n

theorem refreshActsCheckoutB_eq (rows : List (ChangeId × List Flag))
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (files : WorkspaceB) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState)
    (und : ChangeId → List (Nat × List String))
    (hu : ∀ i, und i = BaseScan.undecided st (some i) []) :
    refreshActsCheckoutB rows rep inp files json ws o l st und =
      refreshActsOnRK rows rep {inp with files := files.toW} json ws o l st := by
  rw [refreshActsOnRK_eq_open]
  simp only [refreshActsCheckoutB, refreshActsOnRKOpen, refreshOnCheckoutB_eq (hu := hu),
    refreshOnFIKRows_eq_arrays, hu]
  rfl

def refreshSidesCheckoutB (ws : String) (json : Bool) (inp : Input) (files : WorkspaceB)
    (st : FState) (acts : List Action) : List Action :=
  if !endsOk acts then acts else
  match Base.parse inp.base, refreshTarget ws st with
  | some (.change n), some (s, h) =>
    let uh := BaseScan.undecided s (some h) []
    if uh.isEmpty then acts else
    let mine := mkWorkspaceB (files.filter fun (p, _) => !p.contains ".mochi")
    if !eqWB mine (viewFilesAnyBA s (s.changeView n)) then acts else
    acts ++ sideWrites s (s.changeView h) (wsDir ws) uh
  | _, _ => acts

theorem refreshSidesCheckoutB_eq (ws : String) (json : Bool) (inp : Input) (files : WorkspaceB)
    (st : FState) (acts : List Action) :
    refreshSidesCheckoutB ws json inp files st acts =
      refreshSides (.refresh ws json) {inp with files := files.toW} st acts := by
  simp only [refreshSidesCheckoutB, refreshSides, BaseScan.undecided_eq,
    eqWB_eq, mkWorkspaceB_toW, viewFilesAnyBA_eq]
  have hf : WorkspaceB.toW (files.filter fun p => !p.1.contains ".mochi") =
      files.toW.filter (fun p => !p.1.contains ".mochi") :=
    Mochi.Foot.RefreshRd.toW_filter (fun p _ => !p.contains ".mochi") files
  simp only [hf, bne]
  rfl

def refreshSidesCachedB (und : ChangeId → List (Nat × List String)) (ws : String) (json : Bool)
    (inp : Input) (files : WorkspaceB) (st : FState) (acts : List Action) : List Action :=
  match st.frontier with
  | [h] =>
    if !endsOk acts then acts else
    match Base.parse inp.base with
    | some (.change n) =>
      let uh := und h
      if uh.isEmpty then acts else
      let mine := mkWorkspaceB (files.filter fun (p, _) => !p.contains ".mochi")
      if !eqWB mine (viewFilesAnyBA st (st.changeView n)) then acts else
      acts ++ sideWrites st (st.changeView h) (wsDir ws) uh
    | _ => acts
  | _ => refreshSidesCheckoutB ws json inp files st acts

theorem refreshSidesCachedB_eq (und : ChangeId → List (Nat × List String)) (ws : String) (json : Bool)
    (inp : Input) (files : WorkspaceB) (st : FState) (acts : List Action)
    (hu : ∀ i, und i = BaseScan.undecided st (some i) []) :
    refreshSidesCachedB und ws json inp files st acts = refreshSidesCheckoutB ws json inp files st acts := by
  unfold refreshSidesCachedB
  cases hf : st.frontier with
  | nil => rfl
  | cons h hs =>
    cases hs with
    | cons h2 hs => rfl
    | nil =>
      simp only [refreshSidesCheckoutB, refreshTarget, hf, hu]
      split <;> try rfl
      cases Base.parse inp.base with
      | none => rfl
      | some b => cases b <;> rfl

end Mochi.Impl.Agent

namespace Mochi.Remote
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def planRefreshCheckoutB (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (ws : String) (json : Bool)
    (i : InputB) (S : SnapT) : Plan :=
  match rows, S.st with
  | some rs, .ok st =>
    if prov && hotGate st then
      let inp := {i.meta with now}
      let cached := RefreshUndecided.prepare st
      let und := cached.get
      let acts := refreshActsCheckoutB rs hotRep inp i.files json ws
        ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st und
      let (b, msgs) := Crash.batchOf acts
      ⟨b, msgs.filter serverSide,
        .acts (refreshSidesCachedB und ws json inp i.files st (msgs.filter clientSide))⟩
    else mkOfResolveCT prov rows kept tab now (.agent (.refresh ws json) i) S
  | _, _ => mkOfResolveCT prov rows kept tab now (.agent (.refresh ws json) i) S

theorem planRefreshCheckoutB_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (ws : String) (json : Bool)
    (i : InputB) (S : SnapT) :
    planRefreshCheckoutB prov rows kept tab now ws json i S =
      mkOfResolveCT prov rows kept tab now (.agent (.refresh ws json) i) S := by
  unfold planRefreshCheckoutB
  cases rows with
  | none => rfl
  | some rs =>
    cases hs : S.st with
    | error e => rfl
    | ok st =>
      dsimp only
      split
      · next hot =>
        simp only [refreshActsCheckoutB_eq (hu := RefreshUndecided.prepare_eq st),
          refreshSidesCachedB_eq (hu := RefreshUndecided.prepare_eq st),
          refreshSidesCheckoutB_eq, InputB.meta_files]
        simp only [mkOfResolveCT, mkOfGT, ReqB.toReq, planOnXKPT, fixPlanKPT, hs,
          retryFixKP, retryFix, planOnBRRT, agentOnBRRT, runAOnGRR, ACmd.json,
          hot, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [InputB.meta, InputB.toInput, WorkspaceB.toW, bl, BA.toList_data]
      · rfl

def mkOfRefreshCheckoutB (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (req : ReqB) (S : SnapT) : Plan :=
  match req with
  | .agent (.refresh ws j) i => planRefreshCheckoutB prov rows kept tab now ws j i S
  | _ => mkOfResolveCT prov rows kept tab now req S

@[csimp] theorem mkOfResolveCT_eq_refreshCheckoutB : @mkOfResolveCT = @mkOfRefreshCheckoutB := by
  funext prov rows kept tab now req S
  cases req with
  | agent cmd i =>
    cases cmd <;> try rfl
    exact (planRefreshCheckoutB_eq ..).symm
  | other r => rfl

end Mochi.Remote
