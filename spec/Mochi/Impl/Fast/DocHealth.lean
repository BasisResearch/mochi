import Mochi.Impl.Fast.Proof.CliTwin

namespace Mochi.Impl.Fast
open Mochi Mochi.Impl Mochi.Impl.Cli

def freshDocIds (bound : Nat) : List Nat → Std.HashSet Nat → Bool
  | [],_ => true
  | x::xs,seen => decide (bound ≤ x) && !seen.contains x && freshDocIds bound xs (seen.insert x)

theorem freshDocIds_eq (bound : Nat) : ∀ (xs : List Nat) (seen : Std.HashSet Nat),
    freshDocIds bound xs seen = true ↔
      (∀ x ∈ xs, bound ≤ x ∧ seen.contains x = false) ∧ xs.Nodup := by
  intro xs
  induction xs with
  | nil => intro seen; simp [freshDocIds]
  | cons x xs ih =>
    intro seen
    simp only [freshDocIds,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',ih,
      List.nodup_cons,List.forall_mem_cons,Std.HashSet.contains_insert,Bool.or_eq_false_iff,beq_eq_false_iff_ne]
    constructor
    · rintro ⟨⟨hb,hs⟩,⟨ht,hn⟩⟩
      refine ⟨⟨⟨hb,hs⟩,fun y hy => ⟨(ht y hy).1,(ht y hy).2.2⟩⟩,?_,hn⟩
      intro hx
      exact (ht x hx).2.1 rfl
    · rintro ⟨⟨⟨hb,hs⟩,ht⟩,hx,hn⟩
      refine ⟨⟨hb,hs⟩,⟨?_,hn⟩⟩
      intro y hy
      refine ⟨(ht y hy).1,?_,(ht y hy).2⟩
      intro he
      exact hx (he ▸ hy)

def docSubmitOK (st : FState) (o : CObj) : Bool :=
  freshDocIds st.nextId (o.edits.map CEdit.id) {} && o.deps.all st.changes.contains

theorem docSubmitOK_sound {st : FState} {o : CObj} (h : docSubmitOK st o = true) :
    (∀ e ∈ o.edits, st.nextId ≤ e.id) ∧ (o.edits.map CEdit.id).Nodup ∧
      ∀ d ∈ o.deps, st.changes.contains d = true := by
  have h' : freshDocIds st.nextId (o.edits.map CEdit.id) {} = true ∧ o.deps.all st.changes.contains = true :=
    by simpa only [docSubmitOK,Bool.and_eq_true] using h
  obtain ⟨hf,hd⟩ := h'
  obtain ⟨hf,hn⟩ := (freshDocIds_eq st.nextId _ _).1 hf
  exact ⟨fun e he => (hf e.id (List.mem_map.2 ⟨e,he,rfl⟩)).1,hn,List.all_eq_true.1 hd⟩

def DocReach (st : FState) : Prop :=
  st.Inv ∧ ∃ s, st.SRel s ∧ EStore.Run EStore.init s

theorem doc_run_snoc {a b c : EStore} (h : EStore.Run a b) (step : EStore.Step b c) :
    EStore.Run a c := by
  induction h with
  | refl => exact .step step (.refl _)
  | step hs _ ih => exact .step hs (ih step)

theorem DocReach.with_ol {st : FState} (h : DocReach st) (objs : FObjs) (log : List (Record Hash)) :
    DocReach {st with objs := objs,log := log} := by
  obtain ⟨I,s,hr,run⟩ := h
  exact ⟨I.with_ol objs log,s,hr.with_ol objs log,run⟩

theorem DocReach.initial (objs : FObjs) : DocReach {(default : FState) with objs := objs} := by
  exact DocReach.with_ol (⟨FState.inv_empty,EStore.init,srel_init,.refl _⟩ : DocReach default) objs []

theorem DocReach.submit {st next : FState} (h : DocReach st) {o : CObj}
    (hok : docSubmitOK st o = true) (hs : st.submit o = some next) : DocReach next := by
  obtain ⟨I,s,hr,run⟩ := h
  obtain ⟨hf,hn,hd⟩ := docSubmitOK_sound hok
  obtain ⟨I2,t,ht,rel⟩ := sim_submit_core I hr hf hn hd hs
  exact ⟨I2,t,rel,doc_run_snoc run (.submit _ ht)⟩

theorem DocReach.land {st next : FState} (h : DocReach st) {c : Nat}
    (hl : st.land c = some next) : DocReach next := by
  obtain ⟨I,s,hr,run⟩ := h
  obtain ⟨I2,t,ht,rel⟩ := FState.sim_land_core I hr run hl
  exact ⟨I2,t,rel,doc_run_snoc run (.land _ ht)⟩

#print axioms freshDocIds_eq
#print axioms docSubmitOK_sound
#print axioms DocReach.submit
#print axioms DocReach.land
end Mochi.Impl.Fast
