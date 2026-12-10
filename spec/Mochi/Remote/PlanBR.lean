import Mochi.Hot.ResolveH
import Mochi.Remote.PlanB

/-!
# C27-P2: the daemon's plan with `resolve` on the hot paths

`planOnBR prov rows` is `planOnBI prov (itemsC rows)` (the plan the daemon makes
with its kept flags table) with `resolve` planned by `runAOnGRK`: the hot reply,
and the list of what is still open from the table extended by the landing.
`planOnBR_eq`: on a snapshot of a store built by `mochi` commands whose kept table
is `rows`, it is that plan; `planOnBR_H`: and so the plan from the head source
(`planOnBH`, `planOnBH_eq`).
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def agentOnBR (prov : Bool) (rows : List (ChangeId × List Flag)) (cmd : ACmd) (inp : Input) (S : SnapB) :
    List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnGRK (prov && hotGate st) rows cmd inp ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st

def planOnBR (prov : Bool) (rows : List (ChangeId × List Flag)) (now : Nat) : Req → SnapB → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnBR prov rows cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | r, S => planOnBH prov now r S

theorem agentOnBR_eq (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool) (rows : List (ChangeId × List Flag))
    {S : SnapB} (h : SnapOK S.toSnap) (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (cmd : ACmd) (inp : Input) :
    agentOnBR prov rows cmd inp S = agentOnGI prov (itemsC rows) cmd inp S.toSnap := by
  obtain ⟨o, l, s⟩ := S
  cases hs : s with
  | error e => subst hs; rfl
  | ok st =>
    subst hs
    have hl : FState.load o.toList l.toList = .ok st := by
      have := h; simp only [SnapOK, SnapB.toSnap] at this; exact this.symm
    exact runAOnGRK_eq hF hR hl (prov && hotGate st)
      (fun hg => hprov (by simp at hg; exact hg.1)) (hT st rfl) cmd inp

/-- **The array plan with the hot `resolve` is the daemon's plan with its table**. -/
theorem planOnBR_eq (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool) (rows : List (ChangeId × List Flag))
    {S : SnapB} (h : SnapOK S.toSnap) (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (now : Nat) (req : Req) :
    planOnBR prov rows now req S = planOnGI prov (itemsC rows) now req S.toSnap := by
  cases req with
  | agent cmd inp => simp only [planOnBR, planOnGI, agentOnBR_eq hF hR prov rows h hprov hT]
  | pull n hh log => exact planOnBH_eq prov now (.pull n hh log) S
  | forge q => exact planOnBH_eq prov now (.forge q) S
  | search a => exact planOnBH_eq prov now (.search a) S

/-- **And so it is the plan from the head source** (`planOnBH`). -/
theorem planOnBR_H (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool) (rows : List (ChangeId × List Flag))
    {S : SnapB} (h : SnapOK S.toSnap) (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → TabOK st rows) (now : Nat) (req : Req) :
    planOnBR prov rows now req S = planOnBH prov now req S := by
  rw [planOnBR_eq hF hR prov rows h hprov hT, planOnBH_eq]
  exact planOnGI_itemsC prov rows (S := S.toSnap) hT now req

end Mochi.Remote
