import Mochi.Hot.MergeOn
import Mochi.Hot.Wire
import Mochi.Remote.HotPlan

/-!
# C27-G: the daemon's plan, with the hot paths behind a gate

`planOnG prov` plans `mochi land` and `refresh`'s report on the hot state only when
`prov` (the store's provenance was verified: it is a `Twin` store, board C27-G)
and the runtime checkers pass (`hotGate`: store order, unique ids);
otherwise through the history, exactly as `planOn`. `workspace new` and
`refresh` never reload the store (`headWorkspaceOn`, `refreshActsOn`).

`planOnG_eq`: on every snapshot that is the load of its bytes (`SnapOK`), the
plan is `planOn`'s; `Twin` (and no hash collisions) is assumed only when `prov`
holds. `planOnG_ok`: no batch on a snapshot that does not load (`MkOK`).
-/

namespace Mochi.Impl.Agent

open Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge Mochi.Forge.Json

/-- The runtime checkers: changes listed in store order with their deps first
(`ordOK`) and each id once. Whether a landing on `main` is linear (`linBits`) is
not a gate: the hot report takes the fast test per change where it holds and
the reachability test where it does not (`staleH_eq`). -/
def hotGate (st : FState) : Bool :=
  ordOK st &&
  (let ids := st.storeOrder.toList
   (Std.HashSet.ofList ids).size == ids.length)

/-- The landing report from the hot index. -/
def hotRep (st2 : FState) (cid : ChangeId) : Except String (FState × Change R × Report) :=
  reportDataOnH st2 (HotIx.build st2) cid

theorem hotRep_eq {d rd : Disk} (h : Twin d rd) {st2 : FState} (hl : FState.load d.objs d.log = .ok st2)
    (cid : ChangeId) : hotRep st2 cid = reportDataOn st2 cid := by
  have e1 := reportDataH_eq h cid
  unfold reportDataH reportDataF at e1
  rw [hl] at e1
  dsimp only at e1
  unfold hotRep
  rw [e1]
  exact reportDataOnF_eq_On h hl cid

theorem refreshActsOn_hot (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {rd : Disk}
    (htw : Twin ⟨o, l⟩ rd) {st : FState} (h : FState.load o l = .ok st) (inp : Input) (json : Bool) (ws : String) :
    refreshActsOn hotRep inp json ws o l st = refreshActs inp json ws o l st :=
  refreshActsOn_eq h hotRep (fun d => ∃ rd, Twin d rd) ⟨rd, htw⟩
    (fun o' l' ag it ⟨_, ht⟩ => twin_runsAs hF hR ht ⟨[(.mergeHeads ag it, [])], rfl⟩)
    (fun o' l' st' ⟨_, ht⟩ _ files dir ag n st2 hl2 => by
      obtain ⟨_, ht2⟩ := twin_runsAs hF hR ht
        (landStore_runs o' l' files dir ag "refresh" [] (some n) st'.nextChange)
      exact hotRep_eq ht2 hl2 _)
    inp json ws

/-- `runAOnF` with `workspace new` and `refresh` not reloading the store, and
the landing and refresh reports on the hot state when `hot`. -/
def runAOnG (hot : Bool) (cmd : ACmd) (inp : Input) (o l : Bytes) (st : FState) : List Action :=
  let json := cmd.json
  match cmd with
  | .wsNew n none _ =>
    if !validWsName n then failA json s!"invalid workspace name {n}" else
    if !inp.files.isEmpty || !inp.base.isEmpty then failA json s!"workspace {n} already exists" else
    headWorkspaceOn inp json n o l st
  | .wsView n _ =>
    if !validWsName n then failA json s!"invalid workspace name {n}" else
    if !inp.files.isEmpty || !inp.base.isEmpty then failA json s!"workspace {n} already exists" else
    headViewOn inp json n o l st
  | .refresh ws _ => refreshActsOn (if hot then hotRep else reportDataOn) inp json ws o l st
  | .land .. => if hot then runAOnH cmd inp o l st else runAOnF cmd inp o l st
  | cmd => runAOnF cmd inp o l st

theorem runAOnG_eq (hF : NoCollisionF) (hR : NoCollisionR) {o l : Bytes} {st : FState}
    (h : FState.load o l = .ok st) (hot : Bool) (htw : hot = true → ∃ rd, Twin ⟨o, l⟩ rd)
    (cmd : ACmd) (inp : Input) : runAOnG hot cmd inp o l st = runAOnF cmd inp o l st := by
  cases cmd with
  | wsNew n at_ j =>
    cases at_ with
    | none => simp only [runAOnG, runAOnF, runAOn, headWorkspaceOn_eq h]
    | some i => rfl
  | wsView n j => simp only [runAOnG, runAOnF, runAOn, headViewOn_eq h]
  | refresh ws j =>
    cases hot with
    | false => simp only [runAOnG, runAOnF, runAOn, Bool.false_eq_true, ↓reduceIte, refreshActsOn_hist h]
    | true =>
      obtain ⟨rd, ht⟩ := htw rfl
      simp only [runAOnG, runAOnF, runAOn, ↓reduceIte, refreshActsOn_hot hF hR ht h]
  | land ws ag it rd j =>
    cases hot with
    | false => rfl
    | true =>
      obtain ⟨rd0, ht⟩ := htw rfl
      simp only [runAOnG, ↓reduceIte]
      exact runAOnH_eq hF hR ht h _ inp
  | _ => rfl

end Mochi.Impl.Agent

namespace Mochi.Remote

open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast

/-- The gate on a snapshot: provenance verified and the runtime checkers pass. -/
def gateOn (prov : Bool) (S : Snap) : Bool :=
  prov && match S.st with
    | .ok st => hotGate st
    | .error _ => false

def agentOnG (prov : Bool) (cmd : ACmd) (inp : Input) (S : Snap) : List Action :=
  match S.st with
  | .error e => failA cmd.json e
  | .ok st => runAOnG (prov && hotGate st) cmd inp S.o S.l st

/-- The daemon's plan: the hot paths behind the gate (`planOnG_eq`). -/
def planOnG (prov : Bool) (now : Nat) : Req → Snap → Plan
  | .agent cmd inp, S =>
    let (b, msgs) := Crash.batchOf (agentOnG prov cmd { inp with now := now } S)
    ⟨b, msgs.filter serverSide, .acts (msgs.filter clientSide)⟩
  | r, S => planOn now r S

/-- **The gated plan is `planOn`'s** on every snapshot that is the load of its
bytes; `Twin` is assumed only for a store whose provenance was verified. -/
theorem planOnG_eq (hF : NoCollisionF) (hR : NoCollisionR) (prov : Bool) {S : Snap} (h : SnapOK S)
    (hprov : prov = true → ∃ rd, Twin ⟨S.o, S.l⟩ rd) (now : Nat) (req : Req) :
    planOnG prov now req S = planOn now req S := by
  cases req with
  | agent cmd inp =>
    simp only [planOnG, planOn, agentOnG, agentOn]
    cases hs : S.st with
    | error e => rfl
    | ok st =>
      have hl : FState.load S.o S.l = .ok st := h ▸ hs
      dsimp only
      rw [runAOnG_eq hF hR hl _ (fun hg => hprov (by simp at hg; exact hg.1))]
  | _ => rfl

theorem planOnG_error (prov : Bool) {S : Snap} {e : String} (h : S.st = .error e) (now : Nat) (r : Req) :
    (planOnG prov now r S).batch = none := by
  cases r with
  | agent cmd inp =>
    have := planOn_error h now (.agent cmd inp)
    simp only [planOnG, agentOnG, h] at this ⊢
    simpa [planOn, agentOn, h] using this
  | _ => exact planOn_error h now _

theorem planOnG_ok (prov : Bool) : MkOK (planOnG prov) := fun now req _ _ h => planOnG_error prov h now req

end Mochi.Remote
