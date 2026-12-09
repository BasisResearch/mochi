import Mochi.Hot.Wire
import Mochi.Remote.WsNewB

/-!
# C27: the daemon's plans on the hot paths

`planOnH` is `planOn` with `mochi land` answered by `runAOnH` (the report from
the hot index, the reply without the history). `planOnH_eq`: on a snapshot
that is the load of its bytes (`SnapOK`), of a store built by `mochi`
commands (`Twin`), it is `planOn`, so every statement about `planOn`
(`planOn_agent`, hence `remote_eq_local`) holds of it. `planOnH_error`: it
plans no batch on a snapshot that does not load (`MkOK`), so the machine's
statements (`daemon_run`, `daemon_snaps`) hold with it.
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def agentOnH (cmd : ACmd) (inp : Input) (S : Snap) : List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnH cmd inp S.o S.l st

def planOnH (now : Nat) : Req → Snap → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnH cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | r, S => planOn now r S

theorem planOnH_eq (hF : NoCollisionF) (hR : NoCollisionR) {S : Snap} (h : SnapOK S) {rd : Disk}
    (htw : Twin ⟨S.o, S.l⟩ rd) (now : Nat) (req : Req) : planOnH now req S = planOn now req S := by
  cases req with
  | agent cmd inp =>
    simp only [planOnH, planOn, agentOnH, agentOn]
    cases hs : S.st with
    | error e => rfl
    | ok st =>
      have hl : FState.load S.o S.l = .ok st := h ▸ hs
      simp only [runAOnH_eq hF hR htw hl]
  | _ => rfl

theorem planOnH_error {S : Snap} {e : String} (h : S.st = .error e) (now : Nat) (r : Req) :
    (planOnH now r S).batch = none := by
  cases r with
  | agent cmd inp =>
    have := planOn_error h now (.agent cmd inp)
    simp only [planOnH, agentOnH, h] at this ⊢
    simpa [planOn, agentOn, h] using this
  | _ => exact planOn_error h now _

theorem planOnH_ok : MkOK planOnH := fun now req _ _ h => planOnH_error h now req

end Mochi.Remote
