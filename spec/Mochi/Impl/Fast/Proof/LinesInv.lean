import Mochi.Impl.Fast.Proof.LinesApply

/-!
# The indexes of a fast snapshot are what its ops determine

`Cons E s`: `verts`, `edgesRev`, `inc`, `dels` and `dead` are exactly the
vertices, edges, incoming edges, deletes and dead edge keys determined by the
ops `s.ops` (looked up in `E`). `step` keeps it (`cons_step`), so every
canonical snapshot satisfies it (`cons_canon`).
-/

namespace Mochi.Impl.Fast.LP

open Mochi.Lines

/-- `fe` is one of the two edges of an insert among `os`. -/
def EdgeOf (E : Env) (os : List Nat) (fe : FEdge) : Prop :=
  ∃ c ∈ os, ∃ o u v, E.ops[c]? = some o ∧ o.raw = .ins u v ∧
    (fe = (u, .atom c, c, false) ∨ fe = (.atom c, v, c, true))

/-- Some delete among `os` of `fe`'s target saw `fe`'s creator. -/
def Killed (E : Env) (os : List Nat) (fe : FEdge) : Prop :=
  ∃ y, fe.2.1 = .atom y ∧ ∃ q ∈ os, ∃ qo co, E.ops[q]? = some qo ∧ qo.raw = .del y ∧
    E.ops[fe.creator]? = some co ∧ E.hb co qo = true

structure Cons (E : Env) (s : FL) : Prop where
  verts : ∀ x, s.verts.contains x = true ↔ x ∈ s.ops ∧ ∃ o u v, E.ops[x]? = some o ∧ o.raw = .ins u v
  edges : ∀ fe, fe ∈ s.edgesRev ↔ EdgeOf E s.ops fe
  inc : ∀ y fe, fe ∈ s.inc.getD y [] ↔ fe ∈ s.edgesRev ∧ fe.2.1 = .atom y
  dels : ∀ y q, q ∈ s.dels.getD y [] ↔ q ∈ s.ops ∧ ∃ o, E.ops[q]? = some o ∧ o.raw = .del y
  dead : ∀ k, s.dead.contains k = true ↔ ∃ fe ∈ s.edgesRev, eKey fe = k ∧ Killed E s.ops fe

theorem nat_map_getD_insert {β} {t : NMap β} {k a : Nat} {v f : β} :
    (t.insert k v).getD a f = if k = a then v else t.getD a f := by
  rw [Std.TreeMap.getD_insert]
  simp only [Std.compare_eq_iff_eq]

theorem nat_map_getD_empty {β} {a : Nat} {f : β} : (({} : NMap β)).getD a f = f :=
  Std.TreeMap.getD_emptyc

theorem foldl_insert_contains {l : List FEdge} {d : NSet} {k : Nat} :
    (l.foldl (fun d e => d.insert (eKey e)) d).contains k = true ↔
      d.contains k = true ∨ ∃ e ∈ l, eKey e = k := by
  induction l generalizing d with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons, ih, nat_set_contains_insert, Bool.or_eq_true, beq_iff_eq]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h

theorem cons_empty (E : Env) : Cons E FL.empty := by
  refine ⟨fun x => ?_, fun fe => ?_, fun y fe => ?_, fun y q => ?_, fun k => ?_⟩
  · simp [FL.empty, FL.ops, Std.TreeSet.contains_emptyc]
  · simp [FL.empty, FL.ops, EdgeOf]
  · simp [FL.empty, nat_map_getD_empty]
  · simp [FL.empty, FL.ops, nat_map_getD_empty]
  · simp [FL.empty, Std.TreeSet.contains_emptyc]

/-! ## Fields of `addEdge` and `killIns` -/

section Fields
variable (E : Env) (o : COp) (s : FL) (e : FEdge)

theorem addEdge_verts : (FL.addEdge s e).verts = s.verts := by unfold FL.addEdge; split <;> rfl
theorem addEdge_dels : (FL.addEdge s e).dels = s.dels := by unfold FL.addEdge; split <;> rfl
theorem addEdge_dead : (FL.addEdge s e).dead = s.dead := by unfold FL.addEdge; split <;> rfl
theorem addEdge_edgesRev : (FL.addEdge s e).edgesRev = e :: s.edgesRev := by
  unfold FL.addEdge; split <;> rfl

theorem addEdge_inc (y : Nat) (fe : FEdge) :
    fe ∈ (FL.addEdge s e).inc.getD y [] ↔ fe ∈ s.inc.getD y [] ∨ (fe = e ∧ e.2.1 = .atom y) := by
  unfold FL.addEdge
  split
  · rename_i y' h
    simp only
    rw [nat_map_getD_insert, h]
    by_cases hy : y' = y
    · subst hy; simp [or_comm]
    · rw [if_neg hy]
      constructor
      · exact .inl
      · rintro (h' | ⟨-, h'⟩)
        · exact h'
        · cases h'; exact absurd rfl hy
  · rename_i h
    constructor
    · exact .inl
    · rintro (h' | ⟨-, h'⟩)
      · exact h'
      · exact absurd h' (h y)

/-- The condition of `killIns`. -/
def killC : Prop :=
  ∃ y, e.2.1 = .atom y ∧ (s.dels.getD y []).any (fun q => match E.ops[q]? with
      | some q => E.hb o q
      | none => false) = true

theorem killIns_verts : (FL.killIns E o s e).verts = s.verts := by
  unfold FL.killIns; split
  · split <;> rfl
  · rfl
theorem killIns_dels : (FL.killIns E o s e).dels = s.dels := by
  unfold FL.killIns; split
  · split <;> rfl
  · rfl
theorem killIns_inc : (FL.killIns E o s e).inc = s.inc := by
  unfold FL.killIns; split
  · split <;> rfl
  · rfl
theorem killIns_edgesRev : (FL.killIns E o s e).edgesRev = s.edgesRev := by
  unfold FL.killIns; split
  · split <;> rfl
  · rfl

theorem killIns_dead (k : Nat) : (FL.killIns E o s e).dead.contains k = true ↔
    s.dead.contains k = true ∨ (k = eKey e ∧ killC E o s e) := by
  unfold FL.killIns
  split
  · rename_i y h
    split
    · rename_i hc
      simp only
      rw [nat_set_contains_insert, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro (h' | h')
        · exact .inr ⟨h'.symm, y, h, hc⟩
        · exact .inl h'
      · rintro (h' | ⟨h', -⟩)
        · exact .inr h'
        · exact .inl h'.symm
    · rename_i hc
      refine ⟨.inl, ?_⟩
      rintro (h' | ⟨-, y', hy', hc'⟩)
      · exact h'
      · rw [h] at hy'; cases hy'; exact absurd hc' hc
  · rename_i h
    refine ⟨.inl, ?_⟩
    rintro (h' | ⟨-, y', hy', -⟩)
    · exact h'
    · exact absurd hy' (h y')

end Fields

theorem any_dels_iff {E : Env} {s : FL} (hc : Cons E s) (o : COp) (y : Nat) :
    (s.dels.getD y []).any (fun q => match E.ops[q]? with
      | some q => E.hb o q
      | none => false) = true ↔
    ∃ q ∈ s.ops, ∃ qo, E.ops[q]? = some qo ∧ qo.raw = .del y ∧ E.hb o qo = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨hq', qo, hqo, hr⟩ := (hc.dels y q).1 hq
    rw [hqo] at h
    exact ⟨q, hq', qo, hqo, hr, h⟩
  · rintro ⟨q, hq, qo, hqo, hr, h⟩
    refine ⟨q, (hc.dels y q).2 ⟨hq, qo, hqo, hr⟩, ?_⟩
    rw [hqo]; exact h

/-! ## `step` keeps `Cons` -/

theorem cons_step {E : Env} {s : FL} {i : Nat} {o : COp} (hc : Cons E s) (ho : E.ops[i]? = some o)
    (hid : o.id = i) (hi : i ∉ s.ops) : Cons E (FL.step E o s) := by
  have hops : (FL.step E o s).ops = s.ops ++ [i] := by rw [step_ops, hid]
  have memops : ∀ j, j ∈ s.ops ++ [i] ↔ j ∈ s.ops ∨ j = i := by simp
  cases hr : o.raw with
  | ins u v =>
    have hS : ∀ {β : Type} (f : FL → β), f (FL.step E o s) = f (FL.killIns E o (FL.killIns E o
        (FL.addEdge (FL.addEdge { s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id, verts := s.verts.insert o.id }
          (u, .atom o.id, o.id, false)) (.atom o.id, v, o.id, true))
        (u, .atom o.id, o.id, false)) (.atom o.id, v, o.id, true)) := by
      intro β f; unfold FL.step; rw [hr]
    -- the new op is not a delete
    have hK : ∀ fe, Killed E (s.ops ++ [i]) fe ↔ Killed E s.ops fe := by
      intro fe
      constructor
      · rintro ⟨y, hy, q, hq, qo, co, hqo, hqr, hco, hh⟩
        rcases (memops q).1 hq with hq | rfl
        · exact ⟨y, hy, q, hq, qo, co, hqo, hqr, hco, hh⟩
        · rw [ho] at hqo; cases hqo; rw [hr] at hqr; cases hqr
      · rintro ⟨y, hy, q, hq, qo, co, hqo, hqr, hco, hh⟩
        exact ⟨y, hy, q, List.mem_append_left _ hq, qo, co, hqo, hqr, hco, hh⟩
    have hkC : ∀ (t : FL) (e : FEdge), t.dels = s.dels → e.creator = i →
        (killC E o t e ↔ Killed E s.ops e) := by
      intro t e htd hce
      unfold killC
      rw [htd]
      constructor
      · rintro ⟨y, hy, h⟩
        obtain ⟨q, hq, qo, hqo, hqr, hh⟩ := (any_dels_iff hc o y).1 h
        exact ⟨y, hy, q, hq, qo, o, hqo, hqr, by rw [hce]; exact ho, hh⟩
      · rintro ⟨y, hy, q, hq, qo, co, hqo, hqr, hco, hh⟩
        rw [hce, ho] at hco; cases hco
        exact ⟨y, hy, (any_dels_iff hc o y).2 ⟨q, hq, qo, hqo, hqr, hh⟩⟩
    refine ⟨fun x => ?_, fun fe => ?_, fun y fe => ?_, fun y q => ?_, fun k => ?_⟩
    · simp only [hops]
      rw [hS FL.verts]
      simp only [killIns_verts, addEdge_verts]
      rw [nat_set_contains_insert, Bool.or_eq_true, beq_iff_eq, hc.verts, memops, hid]
      constructor
      · rintro (rfl | ⟨h, h'⟩)
        · exact ⟨.inr rfl, o, u, v, ho, hr⟩
        · exact ⟨.inl h, h'⟩
      · rintro ⟨h | rfl, h'⟩
        · exact .inr ⟨h, h'⟩
        · exact .inl rfl
    · simp only [hops]
      rw [hS FL.edgesRev]
      simp only [killIns_edgesRev, addEdge_edgesRev, List.mem_cons, hc.edges, hid]
      constructor
      · rintro (rfl | rfl | ⟨c, hcm, h⟩)
        · exact ⟨i, by simp, o, u, v, ho, hr, .inr rfl⟩
        · exact ⟨i, by simp, o, u, v, ho, hr, .inl rfl⟩
        · exact ⟨c, List.mem_append_left _ hcm, h⟩
      · rintro ⟨c, hcm, o', u', v', ho', hr', h⟩
        rcases (memops c).1 hcm with hcm | rfl
        · exact .inr (.inr ⟨c, hcm, o', u', v', ho', hr', h⟩)
        · rw [ho] at ho'; cases ho'; rw [hr] at hr'; cases hr'
          rcases h with rfl | rfl
          · exact .inr (.inl rfl)
          · exact .inl rfl
    · rw [hS FL.inc, hS FL.edgesRev]
      simp only [killIns_inc, killIns_edgesRev, addEdge_edgesRev]
      rw [addEdge_inc, addEdge_inc, hc.inc]
      simp only [List.mem_cons, hid]
      constructor
      · rintro ((⟨h, h'⟩ | ⟨rfl, h'⟩) | ⟨rfl, h'⟩)
        · exact ⟨.inr (.inr h), h'⟩
        · exact ⟨.inr (.inl rfl), h'⟩
        · exact ⟨.inl rfl, h'⟩
      · rintro ⟨rfl | rfl | h, h'⟩
        · exact .inr ⟨rfl, h'⟩
        · exact .inl (.inr ⟨rfl, h'⟩)
        · exact .inl (.inl ⟨h, h'⟩)
    · simp only [hops]
      rw [hS FL.dels]
      simp only [killIns_dels, addEdge_dels]
      rw [hc.dels, memops]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨.inl h, h'⟩
      · rintro ⟨h | rfl, o', ho', hr'⟩
        · exact ⟨h, o', ho', hr'⟩
        · rw [ho] at ho'; cases ho'; rw [hr] at hr'; cases hr'
    · simp only [hops]
      rw [hS FL.dead, hS FL.edgesRev]
      rw [killIns_dead, killIns_dead, hkC _ _ (by simp [killIns_dels, addEdge_dels])
        (by simp [FEdge.creator, hid]), hkC _ _ (by simp [killIns_dels, addEdge_dels])
        (by simp [FEdge.creator, hid])]
      simp only [addEdge_dead, killIns_edgesRev, addEdge_edgesRev]
      rw [hc.dead]
      simp only [List.mem_cons, hK, hid]
      constructor
      · rintro ((⟨fe, hfe, hk, hkl⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩)
        · exact ⟨fe, .inr (.inr hfe), hk, hkl⟩
        · exact ⟨_, .inr (.inl rfl), rfl, h⟩
        · exact ⟨_, .inl rfl, rfl, h⟩
      · rintro ⟨fe, rfl | rfl | hfe, rfl, h⟩
        · exact .inr ⟨rfl, h⟩
        · exact .inl (.inr ⟨rfl, h⟩)
        · exact .inl (.inl ⟨fe, hfe, rfl, h⟩)
  | del x =>
    have hstep : FL.step E o s =
        let s1 : FL := { s with opsRev := o.id :: s.opsRev, has := s.has.insert o.id, dels := s.dels.insert x (o.id :: s.dels.getD x []) }
        { s1 with dead := ((s1.inc.getD x []).filter fun e => match E.ops[e.creator]? with
          | some c => E.hb c o
          | none => false).foldl (fun d e => d.insert (eKey e)) s1.dead } := by
      unfold FL.step; rw [hr]; rfl
    have hE : ∀ fe, EdgeOf E (s.ops ++ [i]) fe ↔ EdgeOf E s.ops fe := by
      intro fe
      constructor
      · rintro ⟨c, hcm, o', u', v', ho', hr', h⟩
        rcases (memops c).1 hcm with hcm | rfl
        · exact ⟨c, hcm, o', u', v', ho', hr', h⟩
        · rw [ho] at ho'; cases ho'; rw [hr] at hr'; cases hr'
      · rintro ⟨c, hcm, h⟩
        exact ⟨c, List.mem_append_left _ hcm, h⟩
    refine ⟨fun y => ?_, fun fe => ?_, fun y fe => ?_, fun y q => ?_, fun k => ?_⟩
    · simp only [hops]; rw [hstep]; simp only
      rw [hc.verts, memops]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨.inl h, h'⟩
      · rintro ⟨h | rfl, o', u', v', ho', hr'⟩
        · exact ⟨h, o', u', v', ho', hr'⟩
        · rw [ho] at ho'; cases ho'; rw [hr] at hr'; cases hr'
    · simp only [hops]; rw [hstep]; simp only; rw [hc.edges, hE]
    · rw [hstep]; simp only; exact hc.inc y fe
    · simp only [hops]; rw [hstep]; simp only
      rw [nat_map_getD_insert, memops]
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl, List.mem_cons, hc.dels, hid]
        constructor
        · rintro (rfl | ⟨h, h'⟩)
          · exact ⟨.inr rfl, o, ho, hr⟩
          · exact ⟨.inl h, h'⟩
        · rintro ⟨h | rfl, h'⟩
          · exact .inr ⟨h, h'⟩
          · exact .inl rfl
      · rw [if_neg hxy, hc.dels]
        constructor
        · rintro ⟨h, h'⟩; exact ⟨.inl h, h'⟩
        · rintro ⟨h | rfl, o', ho', hr'⟩
          · exact ⟨h, o', ho', hr'⟩
          · rw [ho] at ho'; cases ho'; rw [hr] at hr'; cases hr'; exact absurd rfl hxy
    · simp only [hops]; rw [hstep]; simp only
      rw [foldl_insert_contains, hc.dead]
      constructor
      · rintro (⟨fe, hfe, hk, hkl⟩ | ⟨e, he, rfl⟩)
        · obtain ⟨y, hy, q, hq, h⟩ := hkl
          exact ⟨fe, hfe, hk, y, hy, q, List.mem_append_left _ hq, h⟩
        · rw [List.mem_filter, hc.inc] at he
          obtain ⟨⟨hfe, hy⟩, hh⟩ := he
          cases hco : E.ops[e.creator]? with
          | none => rw [hco] at hh; cases hh
          | some co =>
            rw [hco] at hh
            exact ⟨e, hfe, rfl, x, hy, i, by simp, o, co, ho, hr, hco, hh⟩
      · rintro ⟨fe, hfe, rfl, y, hy, q, hq, qo, co, hqo, hqr, hco, hh⟩
        rcases (memops q).1 hq with hq | rfl
        · exact .inl ⟨fe, hfe, rfl, y, hy, q, hq, qo, co, hqo, hqr, hco, hh⟩
        · rw [ho] at hqo; cases hqo; rw [hr] at hqr; cases hqr
          refine .inr ⟨fe, ?_, rfl⟩
          rw [List.mem_filter, hc.inc, hco]
          exact ⟨⟨hfe, hy⟩, hh⟩

theorem cons_stepAll {E : Env} : ∀ {A : List Nat} {s : FL}, Cons E s → IdOK E A →
    (∀ i ∈ A, i ∉ s.ops ∧ ∃ o, E.ops[i]? = some o) → A.Nodup → Cons E (stepAll E A s)
  | [], _, h, _, _, _ => h
  | i :: A, s, h, hA, hf, hnd => by
    obtain ⟨o, ho⟩ := (hf i (List.mem_cons_self ..)).2
    have hid := hA i (List.mem_cons_self ..) o ho
    have hst : stepI E s i = FL.step E o s := by simp [stepI, ho]
    show Cons E (stepAll E A (stepI E s i))
    rw [hst]
    refine cons_stepAll (cons_step h ho hid (hf i (List.mem_cons_self ..)).1)
      (hA.mono fun j hj => List.mem_cons_of_mem _ hj) (fun j hj => ⟨?_, (hf j (List.mem_cons_of_mem _ hj)).2⟩)
      (List.nodup_cons.1 hnd).2
    rw [step_ops, List.mem_append, hid, List.mem_singleton]
    rintro (h' | rfl)
    · exact (hf j (List.mem_cons_of_mem _ hj)).1 h'
    · exact (List.nodup_cons.1 hnd).1 hj

theorem cons_canon {E : Env} {s : FL} (hl : IdOK E s.ops) (hs : s = FL.apply E s.ops FL.empty) :
    Cons E s := by
  obtain ⟨h1, h2, h3⟩ := canon_struct hl hs
  have := cons_stepAll (cons_empty E) hl (fun i hi => ⟨by simp [FL.empty, FL.ops], h3 i hi⟩) h2
  rw [← h1] at this
  exact this

end Mochi.Impl.Fast.LP
