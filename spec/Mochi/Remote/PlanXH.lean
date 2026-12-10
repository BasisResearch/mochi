import Mochi.Hot.RetryH
import Mochi.Remote.PlanX

/-!
# C27-P3 in the daemon: retries on the hot paths

`planOnXH prov rows base` is `planOnX base` with a retry answered by `retryFixH`
under the hot gate (`prov && hotGate st`, as the other hot paths), with the kept
flags table `rows` for `resolve`. `planOnXH_eq`: on a snapshot that is the load of
its bytes, of a store built by `mochi` commands when the gate holds, whose kept
table is `rows`, it is `planOnX base`; so its batch is `planOn`'s
(`planOnXH_planOn`).
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

def fixPlanH (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (cmd : ACmd) (inp : Input) (S : SnapB)
    (p : Plan) : Plan :=
  match S.st with
  | .error _ => p
  | .ok st =>
    match retryFixH (prov && hotGate st) rows cmd inp ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts =>
      let (b, msgs) := Crash.batchOf acts
      ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
    | none =>
      match p.reply with
      | .acts a => { p with reply := .acts (refreshSides cmd inp st a) }
      | _ => p

def planOnXH (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (base : Nat → Req → SnapB → Plan)
    (now : Nat) : Req → SnapB → Plan
  | .agent cmd inp, S => fixPlanH prov rows cmd { inp with now := now } S (base now (.agent cmd inp) S)
  | r, S => base now r S

theorem planOnXH_eq (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (base : Nat → Req → SnapB → Plan) {S : SnapB} (h : SnapOK S.toSnap)
    (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → ∀ r, rows = some r → TabOK st r)
    (now : Nat) (req : Req) :
    planOnXH prov rows base now req S = planOnX base now req S := by
  cases req with
  | agent cmd inp =>
    simp only [planOnXH, planOnX, fixPlanH, fixPlan]
    cases hs : S.st with
    | error e => rfl
    | ok st =>
      have hl : FState.load S.o.toList S.l.toList = .ok st := by
        have := h; simp only [SnapOK, SnapB.toSnap] at this; rw [hs] at this; exact this.symm
      have e : retryFixH (prov && hotGate st) rows cmd { inp with now := now }
          ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st =
          retryFix cmd { inp with now := now } ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st :=
        retryFixH_eq hF hR hl (prov && hotGate st) (fun hg => hprov (by simp at hg; exact hg.1)) rows
          (hT st hs) cmd _
      simp only [e]
      rfl
  | pull n hh log => rfl
  | forge q => rfl
  | search a => rfl

/-- **The batch is the daemon's plan's.** -/
theorem planOnXH_planOn (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (base : Nat → Req → SnapB → Plan) {S : SnapB}
    (hb : ∀ now req, base now req S = planOnBH prov now req S) (h : SnapOK S.toSnap)
    (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → ∀ r, rows = some r → TabOK st r)
    (now : Nat) (req : Req) :
    (planOnXH prov rows base now req S).batch = (planOn now req S.toSnap).batch := by
  rw [planOnXH_eq hF hR prov rows base h hprov hT]
  exact planOnX_planOn hF hR prov base hb h hprov now req

end Mochi.Remote
