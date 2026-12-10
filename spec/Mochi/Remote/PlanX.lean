import Mochi.Impl.Agent.RetryR
import Mochi.Remote.PlanBR

/-!
# C15c-R2 in the daemon

`planOnX base` is the plan `base` (the daemon's: `planOnBH`, or `planOnBR` with the
kept flags table) with a retried `land` or `resolve` answered by `retryFix` (the
first reply's extra on the state just before the landing) and `refresh` of a
workspace with no edits writing the sides (`refreshSides`).

`planOnX_batch`: the store batch is `base`'s on every request. `planOnX_planOn`:
on a snapshot that is the load of its bytes, it is `planOn`'s batch (the plan
the daemon's statements are about): on a retry neither has one. `planR`: the
same for the one-process `mochid` (`Server.plan`), `planR_batch`.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def fixPlan (cmd : ACmd) (inp : Input) (S : SnapB) (p : Plan) : Plan :=
  match S.st with
  | .error _ => p
  | .ok st =>
    match retryFix cmd inp ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts =>
      let (b, msgs) := Crash.batchOf acts
      ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
    | none =>
      match p.reply with
      | .acts a => { p with reply := .acts (refreshSides cmd inp st a) }
      | _ => p

def planOnX (base : Nat → Req → SnapB → Plan) (now : Nat) : Req → SnapB → Plan
  | .agent cmd inp, S => fixPlan cmd { inp with now := now } S (base now (.agent cmd inp) S)
  | r, S => base now r S

theorem planOn_retry {cmd : ACmd} {inp : Input} {S : SnapB} {st : FState} (hs : S.st = .ok st) (now : Nat)
    {acts : List Action}
    (h : retryFix cmd { inp with now := now } ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st = some acts) :
    (planOn now (.agent cmd inp) S.toSnap).batch = none := by
  simp only [planOn, agentOn, SnapB.toSnap, hs]
  exact runAOnF_retry h

/-- **The batch is the daemon's plan's** on a snapshot that is the load of its bytes. -/
theorem planOnX_planOn (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool)
    (base : Nat → Req → SnapB → Plan) {S : SnapB} (hb : ∀ now req, base now req S = planOnBH prov now req S)
    (h : SnapOK S.toSnap) (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd) (now : Nat) (req : Req) :
    (planOnX base now req S).batch = (planOn now req S.toSnap).batch := by
  have hP : ∀ now req, base now req S = planOn now req S.toSnap := fun now req => by
    rw [hb, planOnBH_eq, planOnGH_eq, planOnG_eq hF hR prov h hprov]
  cases req with
  | agent cmd inp =>
    simp only [planOnX, fixPlan]
    cases hs : S.st with
    | error e => simp only [hP]
    | ok st =>
      dsimp only
      cases hr : retryFix cmd { inp with now := now } ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st with
      | some acts =>
        dsimp only
        rw [planOn_retry hs now hr]
        exact retryFix_batch hr
      | none =>
        dsimp only
        split <;> simp only [hP]
  | pull n hh log => exact congrArg Plan.batch (hP now _)
  | forge q => exact congrArg Plan.batch (hP now _)
  | search a => exact congrArg Plan.batch (hP now _)

/-! ## One process per request (`mochid` without `serve`) -/

/-- `plan` (`Server.plan`) with the agent commands planned by `runAR`. -/
def planR (now : Nat) (ck : Bytes) : Req → Bytes → Bytes → Plan
  | .agent cmd inp, o, l =>
    let (b, msgs) := Crash.batchOf (runAR cmd { inp with now := now } o l)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | r, o, l => plan now ck r o l

/-- **The batch is `plan`'s.** -/
theorem planR_batch (now : Nat) (ck : Bytes) (req : Req) (o l : Bytes) :
    (planR now ck req o l).batch = (plan now ck req o l).batch := by
  cases req with
  | agent cmd inp =>
    simp only [planR, plan, agentPlan]
    exact runAR_batch cmd _ o l
  | _ => rfl

end Mochi.Remote
