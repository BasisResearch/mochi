import Mochi.Impl.Fast.Lines

/-!
# The shape of `FL.apply`

`FL.apply` skips ids already present (by `has`) and ids missing from the
environment, and otherwise steps. On a snapshot whose `has` is the set of its
ops (`HasOK`), and ids that look up to ops with that id (`IdOK`), it is a plain
fold of `step` over the fresh ids (`apply_struct`). From this:

* `apply_canon`: applying ids to the empty snapshot gives a canonical one;
* `absL_apply`, `absL_join`: the list abstraction commutes with `apply`/`join`.
-/

namespace Mochi.Impl.Fast.LP

open Mochi.Lines Mochi.Impl.LinesS

/-- Ids that look up to ops with that id. -/
def IdOK (E : Env) (l : List Nat) : Prop := ∀ i ∈ l, ∀ o, E.ops[i]? = some o → o.id = i

/-- `has` is the set of the ops. -/
def HasOK (s : FL) : Prop := ∀ i, s.has.contains i = true ↔ i ∈ s.ops

def stepI (E : Env) (s : FL) (i : Nat) : FL :=
  match E.ops[i]? with
  | some o => FL.step E o s
  | none => s

def stepAll (E : Env) (A : List Nat) (s : FL) : FL := A.foldl (stepI E) s

theorem IdOK.mono {E : Env} {l l' : List Nat} (h : IdOK E l) (hs : ∀ i ∈ l', i ∈ l) : IdOK E l' :=
  fun i hi => h i (hs i hi)

theorem nat_set_contains_insert {t : NSet} {k a : Nat} :
    (t.insert k).contains a = (k == a || t.contains a) := by
  rw [Std.TreeSet.contains_insert]
  congr 1
  apply Bool.eq_iff_iff.2
  simp only [beq_iff_eq, Std.compare_eq_iff_eq]

theorem addEdge_opsRev (s : FL) (e : FEdge) : (FL.addEdge s e).opsRev = s.opsRev := by
  unfold FL.addEdge; split <;> rfl

theorem addEdge_has (s : FL) (e : FEdge) : (FL.addEdge s e).has = s.has := by
  unfold FL.addEdge; split <;> rfl

theorem killIns_opsRev (E : Env) (o : COp) (s : FL) (e : FEdge) :
    (FL.killIns E o s e).opsRev = s.opsRev := by
  unfold FL.killIns; split
  · split <;> rfl
  · rfl

theorem killIns_has (E : Env) (o : COp) (s : FL) (e : FEdge) :
    (FL.killIns E o s e).has = s.has := by
  unfold FL.killIns; split
  · split <;> rfl
  · rfl

theorem step_opsRev (E : Env) (o : COp) (s : FL) : (FL.step E o s).opsRev = o.id :: s.opsRev := by
  unfold FL.step
  split
  · simp only [killIns_opsRev, addEdge_opsRev]
  · rfl

theorem step_has (E : Env) (o : COp) (s : FL) : (FL.step E o s).has = s.has.insert o.id := by
  unfold FL.step
  split
  · simp only [killIns_has, addEdge_has]
  · rfl

theorem step_ops (E : Env) (o : COp) (s : FL) : (FL.step E o s).ops = s.ops ++ [o.id] := by
  simp [FL.ops, step_opsRev]

theorem hasOK_empty : HasOK FL.empty := by
  intro i
  simp [FL.empty, FL.ops, Std.TreeSet.contains_emptyc]

theorem hasOK_step {E : Env} {o : COp} {s : FL} (h : HasOK s) : HasOK (FL.step E o s) := by
  intro i
  rw [step_has, step_ops, nat_set_contains_insert, Bool.or_eq_true, h i, List.mem_append,
    List.mem_singleton, beq_iff_eq]
  constructor
  · rintro (h | h)
    · exact .inr h.symm
    · exact .inl h
  · rintro (h | h)
    · exact .inr h
    · exact .inl h.symm

theorem apply_cons (E : Env) (i : Nat) (l : List Nat) (s : FL) :
    FL.apply E (i :: l) s = FL.apply E l (if s.has.contains i then s else stepI E s i) := rfl

theorem apply_append (E : Env) (l l' : List Nat) (s : FL) :
    FL.apply E (l ++ l') s = FL.apply E l' (FL.apply E l s) := by
  simp only [FL.apply, List.foldl_append]

/-- `apply` is a fold of `step` over the fresh ids, in order. -/
theorem apply_struct {E : Env} : ∀ {l : List Nat} {s : FL}, IdOK E l → HasOK s →
    ∃ A, FL.apply E l s = stepAll E A s ∧ (FL.apply E l s).ops = s.ops ++ A ∧
      (∀ i ∈ A, i ∈ l ∧ i ∉ s.ops ∧ ∃ o, E.ops[i]? = some o) ∧ A.Nodup ∧ HasOK (FL.apply E l s)
  | [], s, _, hs => ⟨[], rfl, by simp [FL.apply], by simp, List.nodup_nil, hs⟩
  | i :: l, s, hl, hs => by
    rw [apply_cons]
    have hl' : IdOK E l := hl.mono fun j hj => List.mem_cons_of_mem _ hj
    by_cases hc : s.has.contains i = true
    · rw [if_pos hc]
      obtain ⟨A, h1, h2, h3, h4, h5⟩ := apply_struct hl' hs
      exact ⟨A, h1, h2, fun j hj => ⟨List.mem_cons_of_mem _ (h3 j hj).1, (h3 j hj).2⟩, h4, h5⟩
    · rw [if_neg hc]
      cases ho : E.ops[i]? with
      | none =>
        have : stepI E s i = s := by simp [stepI, ho]
        rw [this]
        obtain ⟨A, h1, h2, h3, h4, h5⟩ := apply_struct hl' hs
        exact ⟨A, h1, h2, fun j hj => ⟨List.mem_cons_of_mem _ (h3 j hj).1, (h3 j hj).2⟩, h4, h5⟩
      | some o =>
        have hid : o.id = i := hl i (List.mem_cons_self ..) o ho
        have hst : stepI E s i = FL.step E o s := by simp [stepI, ho]
        rw [hst]
        have hs' := hasOK_step (E := E) (o := o) hs
        obtain ⟨A, h1, h2, h3, h4, h5⟩ := apply_struct hl' hs'
        have hni : i ∉ s.ops := fun h => hc ((hs i).2 h)
        refine ⟨i :: A, ?_, ?_, ?_, ?_, h5⟩
        · rw [h1]; simp only [stepAll, List.foldl_cons, hst]
        · rw [h2, step_ops, hid]; simp
        · intro j hj
          rcases List.mem_cons.1 hj with rfl | hj
          · exact ⟨List.mem_cons_self .., hni, o, ho⟩
          · obtain ⟨a, b, c⟩ := h3 j hj
            refine ⟨List.mem_cons_of_mem _ a, fun h => b ?_, c⟩
            rw [step_ops]; exact List.mem_append_left _ h
        · refine List.nodup_cons.2 ⟨fun h => (h3 i h).2.1 ?_, h4⟩
          rw [step_ops, hid]; simp

/-- On fresh, distinct ids that look up, `apply` steps through all of them. -/
theorem apply_fresh {E : Env} : ∀ {A : List Nat} {s : FL}, IdOK E A → HasOK s →
    (∀ i ∈ A, i ∉ s.ops ∧ ∃ o, E.ops[i]? = some o) → A.Nodup → FL.apply E A s = stepAll E A s
  | [], _, _, _, _, _ => rfl
  | i :: A, s, hA, hs, hf, hnd => by
    rw [apply_cons]
    have hni : s.has.contains i = false := by
      cases h : s.has.contains i
      · rfl
      · exact absurd ((hs i).1 h) (hf i (List.mem_cons_self ..)).1
    rw [hni]
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨o, ho⟩ := (hf i (List.mem_cons_self ..)).2
    have hid : o.id = i := hA i (List.mem_cons_self ..) o ho
    have hst : stepI E s i = FL.step E o s := by simp [stepI, ho]
    rw [hst, apply_fresh (hA.mono fun j hj => List.mem_cons_of_mem _ hj) (hasOK_step hs)]
    · simp only [stepAll, List.foldl_cons, hst]
    · intro j hj
      refine ⟨?_, (hf j (List.mem_cons_of_mem _ hj)).2⟩
      rw [step_ops, List.mem_append, hid, List.mem_singleton]
      rintro (h | rfl)
      · exact (hf j (List.mem_cons_of_mem _ hj)).1 h
      · exact (List.nodup_cons.1 hnd).1 hj
    · exact (List.nodup_cons.1 hnd).2

/-- Applying ids to the empty snapshot gives a canonical snapshot. -/
theorem apply_canon {E : Env} {l : List Nat} (hl : IdOK E l) :
    FL.apply E l FL.empty = FL.apply E (FL.apply E l FL.empty).ops FL.empty := by
  obtain ⟨A, h1, h2, h3, h4, -⟩ := apply_struct hl hasOK_empty
  have he : FL.empty.ops = [] := rfl
  rw [h2, he, List.nil_append, h1]
  refine (apply_fresh (hl.mono fun i hi => (h3 i hi).1) hasOK_empty
    (fun i hi => ⟨by simp [he], (h3 i hi).2.2⟩) h4).symm

/-- A canonical snapshot's `has` is the set of its ops. -/
theorem hasOK_of_canon {E : Env} {s : FL} (hl : IdOK E s.ops)
    (hs : s = FL.apply E s.ops FL.empty) : HasOK s := by
  obtain ⟨_, -, -, -, -, h⟩ := apply_struct hl hasOK_empty
  rw [hs]; exact h

/-- A canonical snapshot is a fold of `step` over its ops, which are distinct
and look up. -/
theorem canon_struct {E : Env} {s : FL} (hl : IdOK E s.ops) (hs : s = FL.apply E s.ops FL.empty) :
    s = stepAll E s.ops FL.empty ∧ s.ops.Nodup ∧ ∀ i ∈ s.ops, ∃ o, E.ops[i]? = some o := by
  obtain ⟨A, h1, h2, h3, h4, -⟩ := apply_struct hl hasOK_empty
  have he : FL.empty.ops = [] := rfl
  have hA : s.ops = A := by
    conv => lhs; rw [hs]
    rw [h2, he, List.nil_append]
  refine ⟨?_, hA ▸ h4, fun i hi => (h3 i (hA ▸ hi)).2.2⟩
  conv => lhs; rw [hs]
  rw [h1, hA]

/-! ## The list abstraction -/

/-- The reference snapshot of ids `l`, expanded by `ex`. -/
def absL (E : Env) (ex : COp → Op) (l : List Nat) : LSnap :=
  LSnap.apply (l.filterMap fun i => E.ops[i]?.map ex) LSnap.empty

theorem lsnap_step_ops (o : Op) (s : LSnap) : (LSnap.step o s).ops = s.ops ++ [o] := by
  unfold LSnap.step; split <;> rfl

theorem lsnap_apply_append (l l' : List Op) (s : LSnap) :
    LSnap.apply (l ++ l') s = LSnap.apply l' (LSnap.apply l s) := by
  simp only [LSnap.apply, List.foldl_append]

theorem lsnap_apply_cons (o : Op) (l : List Op) (s : LSnap) :
    LSnap.apply (o :: l) s = LSnap.apply l (if s.ops.contains o then s else LSnap.step o s) := by
  simp only [LSnap.apply, List.foldl_cons]

theorem mem_absL {E : Env} {ex : COp → Op} {l : List Nat} {p : Op} :
    p ∈ (absL E ex l).ops ↔ ∃ i ∈ l, ∃ o, E.ops[i]? = some o ∧ ex o = p := by
  unfold absL
  rw [LSnap.mem_apply_ops]
  simp [LSnap.empty, List.mem_filterMap]

theorem absL_snoc {E : Env} {ex : COp → Op} (l : List Nat) (i : Nat) :
    absL E ex (l ++ [i]) = LSnap.apply ([i].filterMap fun i => E.ops[i]?.map ex) (absL E ex l) := by
  unfold absL
  rw [List.filterMap_append, lsnap_apply_append]

/-- The abstraction commutes with `apply`. -/
theorem absL_apply {E : Env} {ex : COp → Op} (hid : ∀ o, (ex o).id = o.id) :
    ∀ {l : List Nat} {s : FL}, HasOK s → IdOK E (s.ops ++ l) →
    absL E ex (FL.apply E l s).ops = LSnap.apply (l.filterMap fun i => E.ops[i]?.map ex) (absL E ex s.ops)
  | [], _, _, _ => rfl
  | i :: l, s, hs, hl => by
    rw [apply_cons]
    have hl' : ∀ s' : FL, (∀ j ∈ s'.ops, j ∈ s.ops ∨ j = i) → IdOK E (s'.ops ++ l) := by
      intro s' hs' j hj
      rcases List.mem_append.1 hj with hj | hj
      · rcases hs' j hj with h | rfl
        · exact hl j (List.mem_append_left _ h)
        · exact hl j (List.mem_append_right _ (List.mem_cons_self ..))
      · exact hl j (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
    cases ho : E.ops[i]? with
    | none =>
      have : (if s.has.contains i = true then s else stepI E s i) = s := by
        split
        · rfl
        · simp [stepI, ho]
      rw [this, List.filterMap_cons, ho]
      exact absL_apply hid hs (hl' s fun j hj => .inl hj)
    | some o =>
      have hoid : o.id = i := hl i (List.mem_append_right _ (List.mem_cons_self ..)) o ho
      rw [List.filterMap_cons, ho]
      simp only [Option.map_some, lsnap_apply_cons]
      by_cases hc : s.has.contains i = true
      · rw [if_pos hc]
        have hm : (absL E ex s.ops).ops.contains (ex o) = true :=
          List.contains_iff_mem.2 (mem_absL.2 ⟨i, (hs i).1 hc, o, ho, rfl⟩)
        rw [if_pos hm]
        exact absL_apply hid hs (hl' s fun j hj => .inl hj)
      · rw [if_neg hc]
        have hst : stepI E s i = FL.step E o s := by simp [stepI, ho]
        have hm : (absL E ex s.ops).ops.contains (ex o) = false := by
          cases h : (absL E ex s.ops).ops.contains (ex o)
          · rfl
          · obtain ⟨j, hj, o', ho', he⟩ := mem_absL.1 (List.contains_iff_mem.1 h)
            have h1 : o'.id = j := hl j (List.mem_append_left _ hj) o' ho'
            have h2 : o'.id = o.id := by rw [← hid o', ← hid o, he]
            exact absurd ((hs i).2 (by rw [← hoid, ← h2, h1]; exact hj)) hc
        rw [hm, hst]
        simp only [Bool.false_eq_true, ite_false]
        rw [absL_apply hid (hasOK_step hs) (hl' _ fun j hj => by
          rw [step_ops, List.mem_append, List.mem_singleton, hoid] at hj; exact hj)]
        rw [step_ops, absL_snoc, hoid, List.filterMap_cons, ho, List.filterMap_nil]
        simp only [Option.map_some, lsnap_apply_cons, hm, Bool.false_eq_true, ite_false]
        rfl

/-- The ops of `l` not in `P`, first occurrences only. -/
def fresh : List Op → List Op → List Op
  | [], _ => []
  | o :: l, P => if o ∈ P then fresh l P else o :: fresh l (P ++ [o])

theorem lsnap_apply_ops : ∀ (l : List Op) (Y : LSnap), (LSnap.apply l Y).ops = Y.ops ++ fresh l Y.ops
  | [], _ => by simp [LSnap.apply, fresh]
  | o :: l, Y => by
    rw [lsnap_apply_cons, fresh]
    by_cases h : o ∈ Y.ops
    · rw [if_pos (List.contains_iff_mem.2 h), if_pos h, lsnap_apply_ops]
    · have hc : Y.ops.contains o = false := by
        cases hh : Y.ops.contains o
        · rfl
        · exact absurd (List.contains_iff_mem.1 hh) h
      rw [hc, if_neg h]
      simp only [Bool.false_eq_true, ite_false]
      rw [lsnap_apply_ops, lsnap_step_ops]
      simp

theorem lsnap_apply_fresh : ∀ (l P : List Op) (X : LSnap), (∀ o ∈ P, o ∈ X.ops) →
    LSnap.apply l X = LSnap.apply (fresh l P) X
  | [], _, _, _ => rfl
  | o :: l, P, X, hP => by
    rw [fresh, lsnap_apply_cons]
    by_cases h : o ∈ P
    · rw [if_pos h, if_pos (List.contains_iff_mem.2 (hP o h))]
      exact lsnap_apply_fresh l P X hP
    · rw [if_neg h, lsnap_apply_cons]
      split
      · rename_i hc
        exact lsnap_apply_fresh l _ X (fun p hp => by
          rcases List.mem_append.1 hp with hp | hp
          · exact hP p hp
          · rw [List.mem_singleton.1 hp]; exact List.contains_iff_mem.1 hc)
      · exact lsnap_apply_fresh l _ _ (fun p hp => by
          rw [lsnap_step_ops]
          rcases List.mem_append.1 hp with hp | hp
          · exact List.mem_append_left _ (hP p hp)
          · exact List.mem_append_right _ hp)

theorem lsnap_join_eq (l : List Op) (X : LSnap) :
    LSnap.join X (LSnap.apply l LSnap.empty) = LSnap.apply l X := by
  unfold LSnap.join
  rw [lsnap_apply_ops]
  exact (lsnap_apply_fresh l [] X (by simp)).symm

end Mochi.Impl.Fast.LP
