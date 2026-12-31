import Mochi.Remote.PlanBR
import Mochi.Hot.RefreshReads
import Mochi.Hot.RefreshOpen
import Mochi.Hot.RefreshFilesArray

namespace Mochi.Impl.Agent

open Mochi Mochi.Impl Mochi.Impl.Fast Mochi.Impl.Cli BuiltInv BuiltMain

def refreshActsOnRK (rows : List (ChangeId × List Flag))
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some (.head _) => failA json "refresh needs a workspace based on a landed change; make a new workspace"
  | some (.change n) =>
    if !st.mainSet.contains n then failA json s!"change {n} has not landed" else
    match st.frontier with
    | [h] => refreshOnFIK (itemsC rows) rep inp json ws o l st n h
    | _ => failA json "expected one checked root"

def refreshActsOnRKOpen (rows : List (ChangeId × List Flag))
    (rep : FState → ChangeId → Except String (FState × Change R × Report))
    (inp : Input) (json : Bool) (ws : String) (o l : Thunk Bytes) (st : FState) : List Action :=
  let dir := wsDir ws
  if (splitPath dir).contains ".mochi" then failA json "a workspace cannot be inside .mochi" else
  match Base.parse inp.base with
  | none => failA json s!"{ws} is not a workspace (no {baseFile dir}; use mochi workspace new)"
  | some (.head _) => failA json "refresh needs a workspace based on a landed change; make a new workspace"
  | some (.change n) =>
    if !st.mainSet.contains n then failA json s!"change {n} has not landed" else
    match st.frontier with
    | [h] => refreshOnFIKRows rows rep inp json ws o l st n h
    | _ => failA json "expected one checked root"

/-- Refresh observes exactly the workspace's open landing ids. The projection
does not construct rendered file/tree/dropped items that are discarded. -/
@[csimp] theorem refreshActsOnRK_eq_open : @refreshActsOnRK = @refreshActsOnRKOpen := by
  funext rows rep inp json ws o l st
  simp only [refreshActsOnRK, refreshActsOnRKOpen, refreshOnFIKRows_eq,
    refreshOnFIK_eq_shared_reads]


def runAOnGRR (hot : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (o l : Thunk Bytes)
    (st : FState) : List Action :=
  if hot then
    match cmd with
    | .refresh ws j => refreshActsOnRK rows hotRep inp j ws o l st
    | cmd => runAOnGRK hot rows cmd inp o l st
  else runAOnGRK hot rows cmd inp o l st

theorem runAOnGRR_eq (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {st : FState}
    (h : FState.load o l = .ok st) (hot : Bool) (htw : hot = true → ∃ rd, Twin ⟨o, l⟩ rd)
    {rows : List (ChangeId × List Flag)} (hT : hot = true → TabOK st rows) (cmd : ACmd) (inp : Input) :
    runAOnGRR hot rows cmd inp (Thunk.pure o) (Thunk.pure l) st =
      runAOnGRK hot rows cmd inp (Thunk.pure o) (Thunk.pure l) st := by
  cases hot with
  | false => rfl
  | true =>
    cases cmd with
    | refresh ws j =>
      simp only [runAOnGRR, ↓reduceIte]
      unfold refreshActsOnRK
      simp only [runAOnGRK, runAOnGIK, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rfl
    | _ => simp only [runAOnGRR, ↓reduceIte]

end Mochi.Impl.Agent

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def agentOnBRR (prov : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (S : SnapB) :
    List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnGRR (prov && hotGate st) rows cmd inp ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st

/-- `planOnBR` with refresh on the kept table (`planOnBRR_eq`). -/
def planOnBRR (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat) : Req → SnapB → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnBRR prov rows cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | r, S => planOnBH prov now r S

theorem agentOnBRR_eq (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool) (rows : List (ChangeId × List Flag))
    {S : SnapB} (h : SnapOK S.toSnap) (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (cmd : ACmd) (inp : Input) :
    agentOnBRR prov rows cmd inp S = agentOnBR prov rows cmd inp S := by
  obtain ⟨o, l, s⟩ := S
  cases hs : s with
  | error e => subst hs; rfl
  | ok st =>
    subst hs
    have hl : FState.load o.toList l.toList = .ok st := by
      have := h; simp only [SnapOK, SnapB.toSnap] at this; exact this.symm
    exact runAOnGRR_eq hF hR hl (prov && hotGate st)
      (fun hg => hprov (by simp at hg; exact hg.1)) (hT st rfl) cmd inp

/-- **It is `planOnBR`** on a snapshot of a store built by `mochi` commands whose kept table is `rows`. -/
theorem planOnBRR_eq (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool) (rows : List (ChangeId × List Flag))
    {S : SnapB} (h : SnapOK S.toSnap) (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (now : Nat) (req : Req) :
    planOnBRR prov rows now req S = planOnBR prov rows now req S := by
  cases req with
  | agent cmd inp => simp only [planOnBRR, planOnBR, agentOnBRR_eq hF hR prov rows h hprov hT]
  | _ => rfl

/-- **And so it is the plan from the head source** (`planOnBH`). -/
theorem planOnBRR_H (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool) (rows : List (ChangeId × List Flag))
    {S : SnapB} (h : SnapOK S.toSnap) (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (now : Nat) (req : Req) :
    planOnBRR prov rows now req S = planOnBH prov now req S := by
  rw [planOnBRR_eq hF hR prov rows h hprov hT]
  exact planOnBR_H hF hR prov rows h hprov hT now req

end Mochi.Remote
