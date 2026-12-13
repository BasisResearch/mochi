import Mochi.Remote.DaemonF
import Mochi.Foot.StoreRd

namespace Mochi.Remote.RdMachine
open Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Agent Mochi.Impl.Fast
open Crash (Batch Obs Ctl walNext loadedOf Call Ret)

structure SnapF where
  o : Thunk ByteArray
  ot : ByteArray
  l : ByteArray
  rd : Except String Foot.StoreRd

def SnapF.bytes (S : SnapF) : ByteArray := S.o.get ++ S.ot

/-- The machine's snapshot operations over reads. -/
structure FOps where
  /-- the reads of the store whose bytes are these (C27-S4-P8: `bootRd`) -/
  boot : ByteArray → ByteArray → Except String Foot.StoreRd
  /-- the reads after a landing's batch is appended (C27-S4-P8: `Rd.after`) -/
  after : Foot.StoreRd → Batch → Except String Foot.StoreRd
  /-- a request's plan on the reads (the planner parts) -/
  plan : Nat → ReqB → SnapF → Plan

def SnapF.boot (F : FOps) (co cl : Bytes) : SnapF :=
  ⟨Thunk.pure co.toByteArray, .empty, cl.toByteArray, F.boot co.toByteArray cl.toByteArray⟩

def SnapF.extendBy (F : FOps) (S : SnapF) (b : Batch) : SnapF :=
  ⟨S.o, S.ot ++ (frames b.objs).toByteArray, S.l ++ (frames b.recs).toByteArray, S.rd.bind (F.after · b)⟩

def SnapF.after (F : FOps) (S : SnapF) (p : Plan) : SnapF :=
  match p.batch with
  | some b => S.extendBy F b
  | none => S

inductive DStateF where
  | wal (c : Ctl) (S : Option SnapF) (pend : Option Plan) (begun : Bool)
  | pub (S : SnapF) (k : DStateF)
  | reply (p : Plan) (S : SnapF) (k : DStateF)
  | refuse (r : Resp) (k : DStateF)
  | stopped (r : Option Resp)

inductive DActF where
  | call (x : Call) (k : Ret → DStateF)
  | emit (o : Obs) (k : DStateF)
  | recv (b : Batch) (k : DStateF)
  | wait (k : Nat × ReqB → DStateF)
  | publish (S : SnapF) (k : DStateF)
  | deliver (p : Plan) (S : SnapF) (k : DStateF)
  | refuse (r : Resp) (k : DStateF)
  | done (r : Option Resp)

/-- `dNextT` over `SnapF`. -/
def dNextF (F : FOps) : DStateF → DActF
  | .pub S k => .publish S k
  | .reply p S k => .deliver p S k
  | .refuse r k => .refuse r k
  | .stopped r => .done r
  | .wal c S pend begun =>
    match walNext c with
    | .call x k => .call x fun r => .wal (k r) S pend begun
    | .emit (.recovered o r) k =>
      match loadedOf c with
      | none => .emit (.recovered o r) (.stopped none)
      | some (co, cl) =>
        .emit (.recovered o r) (.pub (SnapF.boot F co cl) (.wal k (some (SnapF.boot F co cl)) none false))
    | .emit (.begin b) k => .emit (.begin b) (.wal k S pend true)
    | .emit .ack k =>
      match pend, S with
      | some p, some S0 => .emit .ack (.reply p (S0.after F p) (.wal k (some (S0.after F p)) none false))
      | _, _ => .emit .ack (.wal k S none false)
    | .recv k =>
      match S, pend, begun with
      | some S0, none, _ => .wait fun x =>
        let p := F.plan x.1 x.2 S0
        match p.batch with
        | none => .reply p S0 (.wal c (some S0) none false)
        | some _ => .wal c (some S0) (some p) false
      | some S0, some p, false =>
        match p.batch with
        | some b => .recv b (.wal (k b) (some S0) (some p) false)
        | none => .done none
      | some S0, some _, true => .refuse notDurable (.wal c (some S0) none false)
      | none, _, _ => .done none
    | .stop => .done (pend.map fun _ => stopResp)

inductive DEvF where
  | obs (o : Obs)
  | publish (S : SnapF)
  | deliver (p : Plan) (S : SnapF)
  | refuse (r : Resp)
  | done (r : Option Resp)

inductive DRunF (F : FOps) : DStateF → Crash.FS → List DEvF → Prop
  | call {s fs x k r fs' evs} : dNextF F s = .call x k → Crash.Step fs x r fs' → DRunF F (k r) fs' evs →
      DRunF F s fs evs
  | emit {s fs o k evs} : dNextF F s = .emit o k → DRunF F k fs evs → DRunF F s fs (.obs o :: evs)
  | recv {s fs b k evs} : dNextF F s = .recv b k → DRunF F k fs evs → DRunF F s fs evs
  | wait {s fs k evs} (x : Nat × ReqB) : dNextF F s = .wait k → DRunF F (k x) fs evs → DRunF F s fs evs
  | publish {s fs S k evs} : dNextF F s = .publish S k → DRunF F k fs evs → DRunF F s fs (.publish S :: evs)
  | deliver {s fs p S k evs} : dNextF F s = .deliver p S k → DRunF F k fs evs →
      DRunF F s fs (.deliver p S :: evs)
  | refuse {s fs r k evs} : dNextF F s = .refuse r k → DRunF F k fs evs → DRunF F s fs (.refuse r :: evs)
  | done {s fs r} : dNextF F s = .done r → DRunF F s fs [.done r]
  | cut {s fs} : DRunF F s fs []

def dInitF : DStateF := .wal .bootO none none false

def RelF2 (F : SnapF) (S : SnapT) : Prop :=
  F.o = S.o ∧ F.ot = S.ot ∧ F.l = S.l ∧ Foot.StoreReadsFor F.rd S.st ∧ LoadsTo S

/-- What the machine's operations must do (C27-S4-P8 and the planner parts). -/
structure FOk2 (F : FOps) (mkT : Nat → ReqB → SnapT → Plan) : Prop where
  boot : ∀ ob lb, Foot.StoreReadsFor (F.boot ob lb) (FState.loadB ob lb)
  after : ∀ (R : Foot.StoreRd) (st : FState) (ob lb : ByteArray) (b : Batch),
    FState.loadB ob lb = .ok st → st.Inv → R.Agrees st → Foot.StoreReadsFor (F.after R b) (st.extend b.objs b.recs)
  plan : ∀ now req S S', RelF2 S S' → InvSnap S' → F.plan now req S = mkT now req S'

theorem relF2_boot {F : FOps} {mkT} (h : FOk2 F mkT) (co cl : Bytes) :
    RelF2 (SnapF.boot F co cl) (SnapT.boot co cl) := by
  have hl : FState.loadB co.toByteArray cl.toByteArray = FState.load co cl := by
    rw [loadB_eq, Mochi.Impl.BA.toList_toByteArray, Mochi.Impl.BA.toList_toByteArray]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · have := h.boot co.toByteArray cl.toByteArray
    rw [hl] at this
    exact this
  · intro st hst
    have hb : (SnapT.boot co cl).bytes = co.toByteArray := ba_append_empty _
    rw [hb]
    show FState.loadB co.toByteArray cl.toByteArray = .ok st
    rw [hl]; exact hst

theorem relF2_ext {F : FOps} {mkT} (h : FOk2 F mkT) {S : SnapF} {S' : SnapT} (hr : RelF2 S S')
    (hi : InvSnap S') (b : Batch) : RelF2 (S.extendBy F b) (S'.extendBy b) := by
  obtain ⟨ho, hot, hl, hR, hL⟩ := hr
  refine ⟨ho, by simp only [SnapF.extendBy, SnapT.extendBy, hot], by simp only [SnapF.extendBy, SnapT.extendBy, hl], ?_, ?_⟩
  · simp only [SnapF.extendBy, SnapT.extendBy]
    unfold Foot.StoreReadsFor at hR
    cases hr1 : S.rd with
    | ok R =>
      cases hs : S'.st with
      | ok st =>
        rw [hr1, hs] at hR
        exact h.after R st _ _ b (hL st hs) (hi st hs) hR
      | error e => rw [hr1, hs] at hR; exact hR.elim
    | error e =>
      cases hs : S'.st with
      | ok st => rw [hr1, hs] at hR; exact hR.elim
      | error e' => rw [hr1, hs] at hR; exact hR
  · intro st2 hst2
    simp only [SnapT.extendBy] at hst2
    cases hs : S'.st with
    | error e => rw [hs] at hst2; cases hst2
    | ok st =>
      rw [hs] at hst2
      have hl0 := hL st hs
      simp only [SnapT.extendBy, SnapT.bytes]
      rw [← ba_append_assoc, loadB_eq]
      simp only [ba_toList_append, Mochi.Impl.BA.toList_toByteArray]
      rw [loadB_eq] at hl0
      simp only [SnapT.bytes, ba_toList_append] at hl0
      rw [← hst2]
      exact load_append hl0 b.objs b.recs

theorem relF2_after {F : FOps} {mkT} (h : FOk2 F mkT) {S : SnapF} {S' : SnapT} (hr : RelF2 S S')
    (hi : InvSnap S') (p : Plan) : RelF2 (S.after F p) (S'.after p) := by
  unfold SnapF.after SnapT.after
  cases p.batch with
  | none => exact hr
  | some b => exact relF2_ext h hr hi b

inductive RelOpt2 : Option SnapF → Option SnapT → Prop
  | none : RelOpt2 none none
  | some {F S} : RelF2 F S → InvSnap S → RelOpt2 (some F) (some S)

inductive RelS2 : DStateF → DStateT → Prop
  | wal {c S S' pend begun} : RelOpt2 S S' → RelS2 (.wal c S pend begun) (.wal c S' pend begun)
  | pub {S S' k k'} : RelF2 S S' → (InvSnap S' → RelS2 k k') → RelS2 (.pub S k) (.pub S' k')
  | reply {p S S' k k'} : RelF2 S S' → (InvSnap S' → RelS2 k k') → RelS2 (.reply p S k) (.reply p S' k')
  | refuse {r k k'} : RelS2 k k' → RelS2 (.refuse r k) (.refuse r k')
  | stopped {r} : RelS2 (.stopped r) (.stopped r)

inductive RelA2 : DActF → DActT → Prop
  | call {x k k'} : (∀ r, RelS2 (k r) (k' r)) → RelA2 (.call x k) (.call x k')
  | emit {o k k'} : RelS2 k k' → RelA2 (.emit o k) (.emit o k')
  | recv {b k k'} : RelS2 k k' → RelA2 (.recv b k) (.recv b k')
  | wait {k k'} : (∀ x, RelS2 (k x) (k' x)) → RelA2 (.wait k) (.wait k')
  | publish {S S' k k'} : RelF2 S S' → (InvSnap S' → RelS2 k k') → RelA2 (.publish S k) (.publish S' k')
  | deliver {p S S' k k'} : RelF2 S S' → (InvSnap S' → RelS2 k k') → RelA2 (.deliver p S k) (.deliver p S' k')
  | refuse {r k k'} : RelS2 k k' → RelA2 (.refuse r k) (.refuse r k')
  | done {r} : RelA2 (.done r) (.done r)

theorem dNextF_rel2 {F : FOps} {mkT} (h : FOk2 F mkT) {s : DStateF} {t : DStateT} (hs : RelS2 s t) :
    RelA2 (dNextF F s) (dNextT mkT t) := by
  cases hs with
  | pub hS hk => exact .publish hS hk
  | reply hS hk => exact .deliver hS hk
  | refuse hk => exact .refuse hk
  | stopped => exact .done
  | @wal c S S' pend begun ho =>
    simp only [dNextF, dNextT]
    cases walNext c with
    | call x k => exact .call fun r => .wal ho
    | emit o k =>
      cases o with
      | recovered o r =>
        dsimp only
        cases loadedOf c with
        | none => exact .emit .stopped
        | some x =>
          obtain ⟨co, cl⟩ := x
          exact .emit (.pub (relF2_boot h co cl) fun hI => .wal (.some (relF2_boot h co cl) hI))
      | «begin» b => exact .emit (.wal ho)
      | ack =>
        dsimp only
        cases ho with
        | none => cases pend <;> exact .emit (.wal .none)
        | some hr hi =>
          cases pend with
          | none => exact .emit (.wal (.some hr hi))
          | some p =>
            exact .emit (.reply (relF2_after h hr hi p) fun hI => .wal (.some (relF2_after h hr hi p) hI))
    | recv k =>
      dsimp only
      cases ho with
      | none => exact .done
      | @some S0 S0' hr hi =>
        cases pend with
        | none =>
          refine .wait fun x => ?_
          rw [h.plan x.1 x.2 S0 S0' hr hi]
          cases (mkT x.1 x.2 S0').batch with
          | none => exact .reply hr fun _ => .wal (.some hr hi)
          | some _ => exact .wal (.some hr hi)
        | some p =>
          cases begun with
          | false =>
            dsimp only
            cases p.batch with
            | some b => exact .recv (.wal (.some hr hi))
            | none => exact .done
          | true => exact .refuse (.wal (.some hr hi))
    | stop => exact .done

inductive RelEv2 : DEvF → DEvT → Prop
  | obs {o} : RelEv2 (.obs o) (.obs o)
  | publish {S S'} : RelF2 S S' → RelEv2 (.publish S) (.publish S')
  | deliver {p S S'} : RelF2 S S' → RelEv2 (.deliver p S) (.deliver p S')
  | refuse {r} : RelEv2 (.refuse r) (.refuse r)
  | done {r} : RelEv2 (.done r) (.done r)

/-- The events of the two runs, related one for one, until `dNextT` publishes or
delivers a snapshot without the store invariant (`badPub`, `badDel`: its run
ends there; nothing is claimed after). -/
inductive Sim2 : List DEvF → List DEvT → Prop
  | nil : Sim2 [] []
  | cons {e e' l l'} : RelEv2 e e' → Sim2 l l' → Sim2 (e :: l) (e' :: l')
  | badPub {S S' l} : RelF2 S S' → ¬ InvSnap S' → Sim2 (.publish S :: l) [.publish S']
  | badDel {p S S' l} : RelF2 S S' → ¬ InvSnap S' → Sim2 (.deliver p S :: l) [.deliver p S']

/-- **Every run of the machine over reads is matched by a run of `dNextT`**, from a
related state, event for event, until `dNextT` reaches a store without the
invariant (`Sim2`). -/
theorem drunF_drunT2 {F : FOps} {mkT} (h : FOk2 F mkT) {s fs evs} (hr : DRunF F s fs evs) :
    ∀ t, RelS2 s t → ∃ evs', DRunT mkT t fs evs' ∧ Sim2 evs evs' := by
  induction hr with
  | call hn hs _ ih =>
    intro t ht
    have ha := dNextF_rel2 h ht
    rw [hn] at ha
    cases ha' : dNextT mkT t <;> rw [ha'] at ha <;> try cases ha
    rename_i k' hk
    obtain ⟨evs', hrun, hev⟩ := ih _ (hk _)
    exact ⟨evs', .call ha' hs hrun, hev⟩
  | emit hn _ ih =>
    intro t ht
    have ha := dNextF_rel2 h ht
    rw [hn] at ha
    cases ha' : dNextT mkT t <;> rw [ha'] at ha <;> try cases ha
    rename_i k' hk
    obtain ⟨evs', hrun, hev⟩ := ih _ hk
    exact ⟨_, .emit ha' hrun, .cons .obs hev⟩
  | recv hn _ ih =>
    intro t ht
    have ha := dNextF_rel2 h ht
    rw [hn] at ha
    cases ha' : dNextT mkT t <;> rw [ha'] at ha <;> try cases ha
    rename_i k' hk
    obtain ⟨evs', hrun, hev⟩ := ih _ hk
    exact ⟨evs', .recv ha' hrun, hev⟩
  | wait x hn _ ih =>
    intro t ht
    have ha := dNextF_rel2 h ht
    rw [hn] at ha
    cases ha' : dNextT mkT t <;> rw [ha'] at ha <;> try cases ha
    rename_i k' hk
    obtain ⟨evs', hrun, hev⟩ := ih _ (hk x)
    exact ⟨evs', .wait x ha' hrun, hev⟩
  | publish hn _ ih =>
    intro t ht
    have ha := dNextF_rel2 h ht
    rw [hn] at ha
    cases ha' : dNextT mkT t <;> rw [ha'] at ha <;> try cases ha
    rename_i S' k' hS hk
    by_cases hI : InvSnap S'
    · obtain ⟨evs', hrun, hev⟩ := ih _ (hk hI)
      exact ⟨_, .publish ha' hrun, .cons (.publish hS) hev⟩
    · exact ⟨_, .publish ha' .cut, .badPub hS hI⟩
  | deliver hn _ ih =>
    intro t ht
    have ha := dNextF_rel2 h ht
    rw [hn] at ha
    cases ha' : dNextT mkT t <;> rw [ha'] at ha <;> try cases ha
    rename_i S' k' hS hk
    by_cases hI : InvSnap S'
    · obtain ⟨evs', hrun, hev⟩ := ih _ (hk hI)
      exact ⟨_, .deliver ha' hrun, .cons (.deliver hS) hev⟩
    · exact ⟨_, .deliver ha' .cut, .badDel hS hI⟩
  | refuse hn _ ih =>
    intro t ht
    have ha := dNextF_rel2 h ht
    rw [hn] at ha
    cases ha' : dNextT mkT t <;> rw [ha'] at ha <;> try cases ha
    rename_i k' hk
    obtain ⟨evs', hrun, hev⟩ := ih _ hk
    exact ⟨_, .refuse ha' hrun, .cons .refuse hev⟩
  | done hn =>
    intro t ht
    have ha := dNextF_rel2 h ht
    rw [hn] at ha
    cases ha' : dNextT mkT t <;> rw [ha'] at ha <;> try cases ha
    exact ⟨_, .done ha', .cons .done .nil⟩
  | cut => intro t _; exact ⟨[], .cut, .nil⟩

theorem dInitF_rel2 : RelS2 dInitF dInitT := .wal .none

#print axioms dNextF_rel2
#print axioms drunF_drunT2
end Mochi.Remote.RdMachine
