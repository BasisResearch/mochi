import Mochi.Remote.PlanT
import Mochi.Remote.ResolveC
import Mochi.Remote.PlanTabIU
import Mochi.Hot.ThunkedKU

/-!
# The daemon's planner, leaving an untouched conflicted file alone

`mkOfResolveCTU` is the planner `mochid` runs: `mkOfResolveCT` with the land
request planned through `runLandHKGU` (hot) or `runAOnFKU` (not), so a landing
from a base with conflicted files it leaves exactly as they are goes through
and leaves them alone. A resolve is unchanged -- it already names the conflicts
it settles.

`Routine files` collects the conditions under which none of that bites: nothing
is left alone on either path, and the lenient recognition of a prior landing is
the strict one. `mkOfResolveCTU_eq`: under it the plan is `mkOfResolveCT`'s,
hence `mkOf`'s, so every theorem about the daemon's plan still covers an
ordinary landing.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Forge Mochi.Forge.Json

/-- A landing with nothing to leave alone, on either path. -/
structure Routine (files : WorkspaceB) : Prop where
  laB : ∀ (st : FState) (b : Base),
    leftAloneB st (mkWorkspaceB (p4OnB st files (baseOn st b).1).1) (baseOn st b).1 = []
  la : ∀ (st : FState) (b : Base),
    leftAlone st (mkWorkspace (p4FilesOn st files.toW (baseOn st b).1).1) (baseOn st b).1 = []
  plB : PLAgreesB files
  pl : PLAgrees files.toW

def agentLandGTU (tab : Option TabI) (prov : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapT) : List Action :=
  match S.st with
  | .error e => failA j e
  | .ok st =>
    if prov && hotGate st then
      runLandHKGU tab inp files ws ag it rd j ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st
    else runAOnFKU (.land ws ag it rd j) { inp with files := files.toW }
      ⟨fun _ => S.bytes.toList⟩ ⟨fun _ => S.l.toList⟩ st

theorem agentLandGTU_eq (tab : Option TabI) (prov : Bool) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapT)
    (hr : Routine files) :
    agentLandGTU tab prov ws ag it rd j inp files S = agentLandGT tab prov ws ag it rd j inp files S := by
  unfold agentLandGTU agentLandGT
  cases S.st with
  | error e => rfl
  | ok st =>
    dsimp only
    split
    · exact runLandHKGU_eq tab inp files ws ag it rd j _ _ st (hr.laB st) hr.plB
    · exact runAOnFKU_eq _ _ _ _ st (hr.la st) hr.pl

def planLandGTU (tab : Option TabI) (prov : Bool) (ws : String) (ag : Option String) (it : String)
    (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapT) : Plan :=
  let (b, msgs) := Crash.batchOf (agentLandGTU tab prov ws ag it rd j inp files S)
  ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩

theorem planLandGTU_eq (tab : Option TabI) (prov : Bool) (ws : String) (ag : Option String)
    (it : String) (rd : List (List String)) (j : Bool) (inp : Input) (files : WorkspaceB) (S : SnapT)
    (hr : Routine files) :
    planLandGTU tab prov ws ag it rd j inp files S = planLandGT tab prov ws ag it rd j inp files S := by
  unfold planLandGTU planLandGT
  rw [agentLandGTU_eq tab prov ws ag it rd j inp files S hr]

def planLandXKGTU (tab : Option TabI) (prov : Bool) (kept : Option PreK) (now : Nat) (ws : String)
    (ag : Option String) (it : String) (rd : List (List String)) (j : Bool) (i : InputB) (S : SnapT) : Plan :=
  let inp : Input := { i.meta with now := now }
  fixPlanLandBT prov kept ws ag it rd j inp i.files S fun _ =>
    planLandGTU tab prov ws ag it rd j inp i.files S

theorem planLandXKGTU_eq (tab : Option TabI) (prov : Bool) (kept : Option PreK) (now : Nat)
    (ws : String) (ag : Option String) (it : String) (rd : List (List String)) (j : Bool)
    (i : InputB) (S : SnapT) (hr : Routine i.files) :
    planLandXKGTU tab prov kept now ws ag it rd j i S = planLandXKGT tab prov kept now ws ag it rd j i S := by
  unfold planLandXKGTU planLandXKGT
  simp only [planLandGTU_eq tab prov ws ag it rd j _ i.files S hr]

/-- **The daemon's planner over `SnapT`, with the overlap-only gate.** -/
def mkOfGTU (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    (tab : Option TabI) (now : Nat) : ReqB → SnapT → Plan
  | .agent (.land ws ag it rd j) i, S => planLandXKGTU tab prov kept now ws ag it rd j i S
  | r, S => match rows with
    | some rs => planOnXKPT prov (some rs) kept (planOnBRRT prov rs) now r.toReq S
    | none => planOnXKPT prov none kept (planOnBHT prov) now r.toReq S

/-- `mkOfResolveCT` through `mkOfGTU`. -/
def mkOfResolveCTU (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) : ReqB → SnapT → Plan
  | .agent (.resolve ids ws it rd j) i, S =>
    match rows with
    | some rs => planResolveXKCT prov rs kept now ids ws it rd j i S
    | none => mkOfGTU prov rows kept tab now (.agent (.resolve ids ws it rd j) i) S
  | r, S => mkOfGTU prov rows kept tab now r S

/-- **With nothing left alone, the daemon plans as it did.** -/
theorem mkOfResolveCTU_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (kept : Option PreK) (tab : Option TabI) (now : Nat) (r : ReqB) (S : SnapT)
    (hr : ∀ i : InputB, Routine i.files) :
    mkOfResolveCTU prov rows kept tab now r S = mkOfResolveCT prov rows kept tab now r S := by
  rcases r with ⟨cmd, i⟩ | r'
  · cases cmd with
    | land ws ag it rd j =>
      exact planLandXKGTU_eq tab prov kept now ws ag it rd j i S (hr i)
    | resolve ids ws it rd j =>
      cases rows with
      | some rs => rfl
      | none => rfl
    | _ => rfl
  · rfl

end Mochi.Remote
