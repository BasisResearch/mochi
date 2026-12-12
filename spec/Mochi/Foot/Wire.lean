import Mochi.Remote.DaemonF
import Mochi.Remote.PlanT

/-!
# C27-S4-P0: the parts of the split, put together as the machine's planner

`Parts` bundles what the split's tasks prove: P3's footprint builder with
`build_ok`, and one planner part per class of request (`Part on`, with its
`PartSound`). `Parts.plan` routes a request to its part and plans it on the
footprint state built for what that part needs; on a store that did not load
it plans as the daemon does on the error.

**`Parts.plan_ok`**: on related snapshots (`RelF`) it plans exactly what the
daemon's planner over the loaded state plans (`mkOfGT` without its caches),
which is `FOk.plan`. With P8's boot and extension it makes `FOk`, so
`drunF_drunT` holds for the machine without the loaded state.
-/

namespace Mochi.Foot

open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

/-- A planner part for the requests `on` picks, with its proof. -/
structure Part (on : ReqB → Bool) where
  need : Rd → ReqB → Need
  planF : Bool → Option (List (ChangeId × List Flag)) → Nat → Rd → ReqB → SnapB → Plan
  sound : PartSound on need planF

/-- Every part of the split, with the footprint builder. -/
structure Parts where
  build : Rd → Need → FState
  build_ok : ∀ {ob lb : ByteArray} {st : FState}, FState.loadB ob lb = .ok st → st.Inv →
    ∀ R : Rd, R.Agrees st → ∀ N, FootOK (build R N) st N
  land : Part isLand
  rr : Part isRefreshResolve
  ws : Part isWs
  reads : Part isAgentRead
  other : Part isOther

theorem isOther_of {r : ReqB} (h1 : isLand r = false) (h2 : isRefreshResolve r = false)
    (h3 : isWs r = false) (h4 : isAgentRead r = false) : isOther r = true := by
  cases r with
  | other _ => rfl
  | agent c i => simp [isAgentRead, h1, h2, h3] at h4

/-- A part's plan on the footprint it needs, built from the reads. -/
def Part.run {on} (P : Part on) (build : Rd → Need → FState) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (R : Rd) (req : ReqB) (o l : ByteArray) : Plan :=
  P.planF prov rows now R req ⟨o, l, .ok (build R (P.need R req))⟩

/-- The request's part's plan on the reads. -/
def Parts.planR (P : Parts) (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (o l : ByteArray) : Plan :=
  if isLand req then P.land.run P.build prov rows now R req o l
  else if isRefreshResolve req then P.rr.run P.build prov rows now R req o l
  else if isWs req then P.ws.run P.build prov rows now R req o l
  else if isAgentRead req then P.reads.run P.build prov rows now R req o l
  else P.other.run P.build prov rows now R req o l

/-- The machine's planner (`FOps.plan`). -/
def Parts.plan (P : Parts) (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (S : SnapF) : Plan :=
  match S.rd with
  | .ok R => P.planR prov rows now R req S.bytes S.l
  | .error e => daemonPlan prov rows now req ⟨S.bytes, S.l, .error e⟩

theorem Part.run_eq {on} (P : Part on) {build : Rd → Need → FState}
    (hb : ∀ {ob lb : ByteArray} {st : FState}, FState.loadB ob lb = .ok st → st.Inv →
      ∀ R : Rd, R.Agrees st → ∀ N, FootOK (build R N) st N)
    {prov rows now R req} {o l : ByteArray} {st : FState} (hon : on req = true)
    (hl : FState.loadB o l = .ok st) (hi : st.Inv) (hR : R.Agrees st) :
    P.run build prov rows now R req o l = daemonPlan prov rows now req ⟨o, l, .ok st⟩ :=
  P.sound prov rows now R st _ o l req hon hl hi hR (hb hl hi R hR _)

theorem Parts.planR_eq (P : Parts) {prov rows now R req} {o l : ByteArray} {st : FState}
    (hl : FState.loadB o l = .ok st) (hi : st.Inv) (hR : R.Agrees st) :
    P.planR prov rows now R req o l = daemonPlan prov rows now req ⟨o, l, .ok st⟩ := by
  unfold Parts.planR
  by_cases h1 : isLand req = true
  · rw [if_pos h1]; exact P.land.run_eq P.build_ok h1 hl hi hR
  rw [if_neg h1]
  by_cases h2 : isRefreshResolve req = true
  · rw [if_pos h2]; exact P.rr.run_eq P.build_ok h2 hl hi hR
  rw [if_neg h2]
  by_cases h3 : isWs req = true
  · rw [if_pos h3]; exact P.ws.run_eq P.build_ok h3 hl hi hR
  rw [if_neg h3]
  by_cases h4 : isAgentRead req = true
  · rw [if_pos h4]; exact P.reads.run_eq P.build_ok h4 hl hi hR
  rw [if_neg h4]
  simp only [Bool.not_eq_true] at h1 h2 h3 h4
  exact P.other.run_eq P.build_ok (isOther_of h1 h2 h3 h4) hl hi hR

/-- **The parts plan what the daemon's planner plans** on the loaded state the
reads stand for: `FOk.plan` for `mkOfGT` without its caches. -/
theorem Parts.plan_ok (P : Parts) (prov : Bool) (rows : Option (List (ChangeId × List Flag))) :
    ∀ now req (S : SnapF) (S' : SnapT), RelF S S' →
      P.plan prov rows now req S = mkOfGT prov rows none none now req S' := by
  intro now req S S' ⟨ho, hot, hl, hst⟩
  rw [mkOfGT_eq]
  have hb : S.bytes = S'.bytes := by simp only [SnapF.bytes, SnapT.bytes, ho, hot]
  unfold Parts.plan
  unfold RelSt at hst
  cases hr : S.rd with
  | ok R =>
    cases hs : S'.st with
    | ok st =>
      rw [hr, hs] at hst
      obtain ⟨hA, hi, hL⟩ := hst
      rw [hb, hl]
      dsimp only
      rw [P.planR_eq hL hi hA]
      simp only [SnapT.ofT, hs]
      rfl
    | error e => rw [hr, hs] at hst; exact hst.elim
  | error e =>
    cases hs : S'.st with
    | ok st => rw [hr, hs] at hst; exact hst.elim
    | error e' =>
      rw [hr, hs] at hst
      simp only [SnapT.ofT, hs, hb, hl, hst]
      rfl

/-- The machine's operations from the parts and P8's boot and extension. -/
def Parts.ops (P : Parts) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (boot : ByteArray → ByteArray → Except String Rd) (after : Rd → Crash.Batch → Except String Rd) : FOps :=
  ⟨boot, after, P.plan prov rows⟩

/-- **The machine without the loaded state runs as `dNextT`** with the daemon's planner,
given the boot and extension properties (C27-S4-P8). -/
theorem Parts.fok (P : Parts) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (boot : ByteArray → ByteArray → Except String Rd) (after : Rd → Crash.Batch → Except String Rd)
    (hboot : ∀ co cl, RelF (SnapF.boot (P.ops prov rows boot after) co cl) (SnapT.boot co cl))
    (hafter : ∀ S S' b, RelF S S' → RelF (S.extendBy (P.ops prov rows boot after) b) (S'.extendBy b)) :
    FOk (P.ops prov rows boot after) (mkOfGT prov rows none none) :=
  ⟨hboot, hafter, P.plan_ok prov rows⟩

/-! ## Version 2: over `FootOK2`, with P8's boot and extension (`drunF_drunT2`) -/

structure Part2 (on : ReqB → Bool) where
  need : Rd → ReqB → Need
  planF : Bool → Option (List (ChangeId × List Flag)) → Nat → Rd → ReqB → SnapB → Plan
  sound : PartSound2 on need planF

structure Parts2 where
  build : Rd → Need → FState
  build_ok : BuildSound2 build
  land : Part2 isLand
  rr : Part2 isRefreshResolve
  ws : Part2 isWs
  reads : Part2 isAgentRead
  other : Part2 isOther

def Part2.run {on} (P : Part2 on) (build : Rd → Need → FState) (prov : Bool)
    (rows : Option (List (ChangeId × List Flag))) (now : Nat) (R : Rd) (req : ReqB) (o l : ByteArray) : Plan :=
  P.planF prov rows now R req ⟨o, l, .ok (build R (P.need R req))⟩

def Parts2.planR (P : Parts2) (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (R : Rd) (req : ReqB) (o l : ByteArray) : Plan :=
  if isLand req then P.land.run P.build prov rows now R req o l
  else if isRefreshResolve req then P.rr.run P.build prov rows now R req o l
  else if isWs req then P.ws.run P.build prov rows now R req o l
  else if isAgentRead req then P.reads.run P.build prov rows now R req o l
  else P.other.run P.build prov rows now R req o l

def Parts2.plan (P : Parts2) (prov : Bool) (rows : Option (List (ChangeId × List Flag))) (now : Nat)
    (req : ReqB) (S : SnapF) : Plan :=
  match S.rd with
  | .ok R => P.planR prov rows now R req S.bytes S.l
  | .error e => daemonPlan prov rows now req ⟨S.bytes, S.l, .error e⟩

theorem Part2.run_eq {on} (P : Part2 on) {build : Rd → Need → FState} (hb : BuildSound2 build)
    {prov rows now R req} {o l : ByteArray} {st : FState} (hon : on req = true)
    (hl : FState.loadB o l = .ok st) (hi : st.Inv) (hR : R.Agrees st) :
    P.run build prov rows now R req o l = daemonPlan prov rows now req ⟨o, l, .ok st⟩ :=
  P.sound prov rows now R st _ o l req hon hl hi hR (hb hl hi R hR _)

theorem Parts2.planR_eq (P : Parts2) {prov rows now R req} {o l : ByteArray} {st : FState}
    (hl : FState.loadB o l = .ok st) (hi : st.Inv) (hR : R.Agrees st) :
    P.planR prov rows now R req o l = daemonPlan prov rows now req ⟨o, l, .ok st⟩ := by
  unfold Parts2.planR
  by_cases h1 : isLand req = true
  · rw [if_pos h1]; exact P.land.run_eq P.build_ok h1 hl hi hR
  rw [if_neg h1]
  by_cases h2 : isRefreshResolve req = true
  · rw [if_pos h2]; exact P.rr.run_eq P.build_ok h2 hl hi hR
  rw [if_neg h2]
  by_cases h3 : isWs req = true
  · rw [if_pos h3]; exact P.ws.run_eq P.build_ok h3 hl hi hR
  rw [if_neg h3]
  by_cases h4 : isAgentRead req = true
  · rw [if_pos h4]; exact P.reads.run_eq P.build_ok h4 hl hi hR
  rw [if_neg h4]
  simp only [Bool.not_eq_true] at h1 h2 h3 h4
  exact P.other.run_eq P.build_ok (isOther_of h1 h2 h3 h4) hl hi hR

/-- **The parts plan what the daemon's planner plans**, on related snapshots whose
state has the store invariant: `FOk2.plan`. -/
theorem Parts2.plan_ok (P : Parts2) (prov : Bool) (rows : Option (List (ChangeId × List Flag))) :
    ∀ now req (S : SnapF) (S' : SnapT), RelF2 S S' → InvSnap S' →
      P.plan prov rows now req S = mkOfGT prov rows none none now req S' := by
  intro now req S S' ⟨ho, hot, hl, hst, hL⟩ hI
  rw [mkOfGT_eq]
  have hb : S.bytes = S'.bytes := by simp only [SnapF.bytes, SnapT.bytes, ho, hot]
  unfold Parts2.plan
  unfold ReadsFor at hst
  cases hr : S.rd with
  | ok R =>
    cases hs : S'.st with
    | ok st =>
      rw [hr, hs] at hst
      rw [hb, hl]
      dsimp only
      rw [P.planR_eq (hL st hs) (hI st hs) hst]
      simp only [SnapT.ofT, hs]
      rfl
    | error e => rw [hr, hs] at hst; exact hst.elim
  | error e =>
    cases hs : S'.st with
    | ok st => rw [hr, hs] at hst; exact hst.elim
    | error e' =>
      rw [hr, hs] at hst
      simp only [SnapT.ofT, hs, hb, hl, hst]
      rfl

def Parts2.ops (P : Parts2) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (boot : ByteArray → ByteArray → Except String Rd)
    (after : Rd → List Bytes → List Bytes → Except String Rd) : FOps :=
  ⟨boot, fun R b => after R b.objs b.recs, P.plan prov rows⟩

/-- **The machine without the loaded state, from the parts and P8's boot and
extension**: `FOk2`, so `drunF_drunT2` holds for it against the daemon's planner. -/
theorem Parts2.fok (P : Parts2) (prov : Bool) (rows : Option (List (ChangeId × List Flag)))
    (boot : ByteArray → ByteArray → Except String Rd)
    (after : Rd → List Bytes → List Bytes → Except String Rd)
    (hboot : BootSound boot) (hafter : AfterSound after) :
    FOk2 (P.ops prov rows boot after) (mkOfGT prov rows none none) :=
  ⟨hboot, fun R st ob lb b hl hi hR => hafter R st ob lb b.objs b.recs hl hi hR, P.plan_ok prov rows⟩

end Mochi.Foot
