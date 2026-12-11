import Mochi.Remote.PlanXH
import Mochi.Hot.RetryK

/-!
# C27-P3-D (B) in the daemon: a retry's field report from the kept state

`planOnXK prov rows kept base` is `planOnXH prov rows base` with a retried
landing's state before the landing taken from `kept` (`retryFixK`): the daemon
keeps, beside its snapshot, the snapshot before its last landing and that
landing's batch (`PreK`). `planOnXK_eq`: when `kept` describes the snapshot
(`PreOK`; the daemon's snapshots are `S0.after p`, `daemon_snaps`), it is
`planOnXH`, so its batch is `planOn`'s (`planOnXK_planOn`). A kept state
that does not match the landing (another batch, or none) only falls back to
the load (`preOf`).
-/

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

/-- `fixPlanH`, with the plan it may replace computed only when it is used (`p ()`): a
retry is answered here, and the base planner's own answer to a retry reloads the store. -/
def fixPlanK (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (cmd : ACmd)
    (inp : Input) (S : SnapB) (p0 : Unit → Plan) : Plan :=
  match S.st with
  | .error _ => p0 ()
  | .ok st =>
    match retryFixK (prov && hotGate st) rows kept cmd inp ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts =>
      let (b, msgs) := Crash.batchOf acts
      ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
    | none =>
      let p := p0 ()
      match p.reply with
      | .acts a => { p with reply := .acts (refreshSides cmd inp st a) }
      | _ => p

def planOnXK (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    (base : Nat → Req → SnapB → Plan) (now : Nat) : Req → SnapB → Plan
  | .agent cmd inp, S => fixPlanK prov rows kept cmd { inp with now := now } S (fun _ => base now (.agent cmd inp) S)
  | r, S => base now r S

theorem planOnXK_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag))) {kept : Option PreK}
    (base : Nat → Req → SnapB → Plan) {S : SnapB} (hK : PreOK kept S.o.toList S.l.toList)
    (now : Nat) (req : Req) :
    planOnXK prov rows kept base now req S = planOnXH prov rows base now req S := by
  cases req with
  | agent cmd inp =>
    simp only [planOnXK, planOnXH, fixPlanK, fixPlanH]
    cases S.st with
    | error e => rfl
    | ok st =>
      have e : retryFixK (prov && hotGate st) rows kept cmd { inp with now := now }
          ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st =
          retryFixH (prov && hotGate st) rows cmd { inp with now := now }
          ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st :=
        retryFixK_eq hK (prov && hotGate st) rows cmd { inp with now := now } st
      dsimp only
      rw [e]
      cases retryFixH (prov && hotGate st) rows cmd { inp with now := now }
          ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st <;> rfl
  | pull n hh log => rfl
  | forge q => rfl
  | search a => rfl

/-- **The batch is the daemon's plan's.** -/
theorem planOnXK_planOn (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) {kept : Option PreK} (base : Nat → Req → SnapB → Plan) {S : SnapB}
    (hb : ∀ now req, base now req S = planOnBH prov now req S) (h : SnapOK S.toSnap)
    (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → ∀ r, rows = some r → TabOK st r)
    (hK : PreOK kept S.o.toList S.l.toList) (now : Nat) (req : Req) :
    (planOnXK prov rows kept base now req S).batch = (planOn now req S.toSnap).batch := by
  rw [planOnXK_eq prov rows base hK]
  exact planOnXH_planOn hF hR prov rows base hb h hprov hT now req

/-- The kept state of `S0`, extended by batch `b` (the daemon's next snapshot is `S0.after p`). -/
def PreK.ofSnap (S0 : SnapB) (b : Crash.Batch) : Option PreK :=
  match S0.st with
  | .ok st0 => some ⟨st0, ⟨fun _ => S0.l.toList⟩, b.objs, b.recs⟩
  | .error _ => none

/-- **It describes the snapshot after `b`**, when `S0` is the load of its bytes. -/
theorem PreK.ofSnap_ok {S0 : SnapB} (h : SnapOK S0.toSnap) (b : Crash.Batch) :
    PreOK (PreK.ofSnap S0 b) (S0.extendBy b).o.toList (S0.extendBy b).l.toList := by
  intro k hk
  unfold PreK.ofSnap at hk
  cases hs : S0.st with
  | error e => rw [hs] at hk; cases hk
  | ok st0 =>
    rw [hs] at hk
    cases hk
    refine ⟨S0.o.toList, ?_, ?_, ?_⟩
    · have := h; simp only [SnapOK, SnapB.toSnap] at this; rw [hs] at this; exact this.symm
    · simp [SnapB.extendBy]
    · simp [SnapB.extendBy]; rfl

/-! ## A P4 retry's check from the kept state (D17 follow-up)

`planOnXKP` is `planOnXK` with `retryFixKP`: a retried landing that P4 rewrote is
recognised from the kept state instead of a replay of the log. `planOnXKP_eq`:
when the snapshot is the load of its bytes and `kept` describes it, it is
`planOnXK`. -/

def fixPlanKP (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK) (cmd : ACmd)
    (inp : Input) (S : SnapB) (p0 : Unit → Plan) : Plan :=
  match S.st with
  | .error _ => p0 ()
  | .ok st =>
    match retryFixKP (prov && hotGate st) rows kept cmd inp ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st with
    | some acts =>
      let (b, msgs) := Crash.batchOf acts
      ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
    | none =>
      let p := p0 ()
      match p.reply with
      | .acts a => { p with reply := .acts (refreshSides cmd inp st a) }
      | _ => p

def planOnXKP (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (kept : Option PreK)
    (base : Nat → Req → SnapB → Plan) (now : Nat) : Req → SnapB → Plan
  | .agent cmd inp, S => fixPlanKP prov rows kept cmd { inp with now := now } S (fun _ => base now (.agent cmd inp) S)
  | r, S => base now r S

theorem planOnXKP_eq (prov : Bool) (rows : Option (List (ChangeId × List Flag))) {kept : Option PreK}
    (base : Nat → Req → SnapB → Plan) {S : SnapB} (h : SnapOK S.toSnap) (hK : PreOK kept S.o.toList S.l.toList)
    (now : Nat) (req : Req) :
    planOnXKP prov rows kept base now req S = planOnXK prov rows kept base now req S := by
  cases req with
  | agent cmd inp =>
    simp only [planOnXKP, planOnXK, fixPlanKP, fixPlanK]
    cases hs : S.st with
    | error e => rfl
    | ok st =>
      have hl : FState.load S.o.toList S.l.toList = .ok st := by
        have := h; simp only [SnapOK, SnapB.toSnap] at this; rw [hs] at this; exact this.symm
      have e : retryFixKP (prov && hotGate st) rows kept cmd { inp with now := now }
          ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st =
          retryFixK (prov && hotGate st) rows kept cmd { inp with now := now }
          ⟨fun _ => S.o.toList⟩ ⟨fun _ => S.l.toList⟩ st :=
        retryFixKP_eq hK hl (prov && hotGate st) rows cmd { inp with now := now }
      dsimp only
      rw [e]
  | _ => rfl

/-- **The batch is the daemon's plan's.** -/
theorem planOnXKP_planOn (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) {kept : Option PreK} (base : Nat → Req → SnapB → Plan) {S : SnapB}
    (hb : ∀ now req, base now req S = planOnBH prov now req S) (h : SnapOK S.toSnap)
    (hprov : prov = true → ∃ rd, Twin ⟨S.toSnap.o, S.toSnap.l⟩ rd)
    (hT : ∀ st, S.st = .ok st → (prov && hotGate st) = true → ∀ r, rows = some r → TabOK st r)
    (hK : PreOK kept S.o.toList S.l.toList) (now : Nat) (req : Req) :
    (planOnXKP prov rows kept base now req S).batch = (planOn now req S.toSnap).batch := by
  rw [planOnXKP_eq prov rows base h hK]
  exact planOnXK_planOn hF hR prov rows base hb h hprov hT hK now req

end Mochi.Remote
