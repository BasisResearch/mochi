import Mochi.Impl.Fast.Proof.LinesInv
import Mochi.Impl.Fast.Proof.LinesOrder

/-!
# The indexed flatten is the reference flatten

On a canonical snapshot (`Ctx`), each check of `FL.flatten` computes the
corresponding check of `LinesS.flatten` on the expansion `absL E ex s.ops`:
zombie and alive through `inc`/`dead` (`zombie_eq`, `alive_eq`), the order
(`order_eq`, `run_ok`, `run_fail`), the ranking (`rankedOK_eq`), the vertex
check, and the segment searches (`segReachF_eq`). `flatten_eq'` assembles them.
-/

namespace Mochi.Impl.Fast.LP

open Mochi.Lines Mochi.Lines.Incr Mochi.Impl.LinesS

/-- What `flatten_eq` knows about a canonical snapshot. -/
structure Ctx (E : Env) (ex : COp → Op) (s : FL) : Prop where
  cons : Cons E s
  nd : s.ops.Nodup
  look : ∀ i ∈ s.ops, ∃ o, E.ops[i]? = some o ∧ o.id = i
  id : ∀ o, (ex o).id = o.id
  raw : ∀ o, (ex o).raw = o.raw
  /-- Happens-before is only ever asked of an op and a delete (kills). -/
  hb : ∀ i ∈ s.ops, ∀ j ∈ s.ops, ∀ a b, E.ops[i]? = some a → E.ops[j]? = some b → ∀ y, b.raw = .del y →
    E.hb a b = Lines.hb (ex a) (ex b)

def xop (E : Env) (ex : COp → Op) (i : Nat) : Op := ex (E.ops.getD i default)

def toE (E : Env) (ex : COp → Op) (fe : FEdge) : Edge := ⟨fe.1, fe.2.1, xop E ex fe.creator⟩

theorem xop_of {E : Env} {ex : COp → Op} {i : Nat} {o : COp} (h : E.ops[i]? = some o) :
    xop E ex i = ex o := by
  unfold xop; rw [Std.HashMap.getD_eq_getD_getElem?, h]; rfl

theorem any_corr {α β} {l1 : List α} {l2 : List β} {P : α → Bool} {Q : β → Bool} (f : α → β)
    (h1 : ∀ a ∈ l1, f a ∈ l2 ∧ P a = Q (f a)) (h2 : ∀ b ∈ l2, ∃ a ∈ l1, f a = b) :
    l1.any P = l2.any Q := by
  apply Bool.eq_iff_iff.2
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨a, ha, hp⟩
    exact ⟨f a, (h1 a ha).1, (h1 a ha).2 ▸ hp⟩
  · rintro ⟨b, hb, hq⟩
    obtain ⟨a, ha, rfl⟩ := h2 b hb
    exact ⟨a, ha, (h1 a ha).2 ▸ hq⟩

theorem all_corr {α β} {l1 : List α} {l2 : List β} {P : α → Bool} {Q : β → Bool} (f : α → β)
    (h1 : ∀ a ∈ l1, f a ∈ l2 ∧ P a = Q (f a)) (h2 : ∀ b ∈ l2, ∃ a ∈ l1, f a = b) :
    l1.all P = l2.all Q := by
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true]
  constructor
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := h2 b hb
    exact (h1 a ha).2 ▸ h a ha
  · intro h a ha
    exact (h1 a ha).2 ▸ h _ (h1 a ha).1

theorem aKey_inj {a b : Anchor} (h : aKey a = aKey b) : a = b := by
  cases a <;> cases b <;> simp_all [aKey] <;> omega

section
variable {E : Env} {ex : COp → Op} {s : FL} (h : Ctx E ex s)
include h

theorem exs_eq : s.ops.filterMap (fun i => E.ops[i]?.map ex) = s.ops.map (xop E ex) := by
  have : ∀ l : List Nat, (∀ i ∈ l, i ∈ s.ops) →
      l.filterMap (fun i => E.ops[i]?.map ex) = l.map (xop E ex) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      obtain ⟨o, ho, -⟩ := h.look i (hl i (List.mem_cons_self ..))
      rw [List.filterMap_cons, ho, List.map_cons, xop_of ho]
      simp only [Option.map_some]
      rw [ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
  exact this _ fun _ h => h

theorem xop_id {i : Nat} (hi : i ∈ s.ops) : (xop E ex i).id = i := by
  obtain ⟨o, ho, hid⟩ := h.look i hi
  rw [xop_of ho, h.id, hid]

theorem mem_exs {p : Op} : p ∈ s.ops.map (xop E ex) ↔ ∃ i ∈ s.ops, ∃ o, E.ops[i]? = some o ∧ p = ex o := by
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨o, ho, -⟩ := h.look i hi
    exact ⟨i, hi, o, ho, xop_of ho⟩
  · rintro ⟨i, hi, o, ho, rfl⟩
    exact ⟨i, hi, xop_of ho⟩

theorem exs_nodup : (s.ops.map (xop E ex)).Nodup := by
  refine List.pairwise_map.2 (h.nd.imp_of_mem fun {a b} ha hb hne e => hne ?_)
  rw [← xop_id h ha, ← xop_id h hb, e]

theorem mem_edges_exs {e : Edge} : e ∈ edges (s.ops.map (xop E ex)) ↔ ∃ fe ∈ s.edgesRev, toE E ex fe = e := by
  constructor
  · intro he
    unfold edges at he
    obtain ⟨p, hp, he⟩ := List.mem_flatMap.1 he
    obtain ⟨i, hi, o, ho, rfl⟩ := (mem_exs h).1 hp
    have hoid : o.id = i := by
      obtain ⟨o', ho', hid'⟩ := h.look i hi
      rw [ho] at ho'; cases ho'; exact hid'
    rw [h.raw] at he
    cases hr : o.raw with
    | del _ => rw [hr] at he; cases he
    | ins u v =>
      rw [hr] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rw [h.id, hoid] at he
      rcases he with rfl | rfl
      · refine ⟨(u, .atom i, i, false), (h.cons.edges _).2 ⟨i, hi, o, u, v, ho, hr, .inl rfl⟩, ?_⟩
        simp [toE, FEdge.creator, xop_of ho]
      · refine ⟨(.atom i, v, i, true), (h.cons.edges _).2 ⟨i, hi, o, u, v, ho, hr, .inr rfl⟩, ?_⟩
        simp [toE, FEdge.creator, xop_of ho]
  · rintro ⟨fe, hfe, rfl⟩
    obtain ⟨c, hc, o, u, v, ho, hr, hfe'⟩ := (h.cons.edges fe).1 hfe
    have hoid : o.id = c := by
      obtain ⟨o', ho', hid'⟩ := h.look c hc
      rw [ho] at ho'; cases ho'; exact hid'
    unfold edges
    refine List.mem_flatMap.2 ⟨ex o, (mem_exs h).2 ⟨c, hc, o, ho, rfl⟩, ?_⟩
    rw [h.raw, hr]
    simp only [List.mem_cons, List.not_mem_nil, or_false, h.id, hoid]
    rcases hfe' with rfl | rfl
    · exact .inl (by simp [toE, FEdge.creator, xop_of ho])
    · exact .inr (by simp [toE, FEdge.creator, xop_of ho])

/-- `eKey` is injective on the edges. -/
theorem eKey_inj {fe fe' : FEdge} (hfe : fe ∈ s.edgesRev) (hfe' : fe' ∈ s.edgesRev)
    (hk : eKey fe = eKey fe') : fe = fe' := by
  obtain ⟨c, -, o, u, v, ho, hr, h1⟩ := (h.cons.edges fe).1 hfe
  obtain ⟨c', -, o', u', v', ho', hr', h2⟩ := (h.cons.edges fe').1 hfe'
  have key : ∀ (b b' : Bool), 2 * c + (if b then 1 else 0) = 2 * c' + (if b' then 1 else 0) →
      c = c' ∧ b = b' := by
    intro b b' e; cases b <;> cases b' <;> simp at e ⊢ <;> omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    obtain ⟨rfl, hb⟩ := key _ _ hk <;> simp at hb <;>
    (rw [ho] at ho'; cases ho'; rw [hr] at hr'; cases hr'; rfl)

theorem dead_eq {fe : FEdge} (hfe : fe ∈ s.edgesRev) :
    FL.deadE s fe = (toE E ex fe).dead (s.ops.map (xop E ex)) := by
  obtain ⟨c, hc, o, u, v, ho, hr, -⟩ := (h.cons.edges fe).1 hfe
  have hcr : fe.creator ∈ s.ops := by
    rcases (h.cons.edges fe).1 hfe with ⟨c, hc, o, u, v, ho, hr, rfl | rfl⟩ <;> exact hc
  apply Bool.eq_iff_iff.2
  unfold FL.deadE
  rw [h.cons.dead]
  constructor
  · rintro ⟨fe', hfe', hk, y, hy, q, hq, qo, co, hqo, hqr, hco, hh⟩
    have e := eKey_inj h hfe' hfe hk
    subst e
    have hd : (toE E ex fe').dst = .atom y := hy
    rw [Proof.dead_iff hd]
    refine ⟨ex qo, (mem_exs h).2 ⟨q, hq, qo, hqo, rfl⟩, by rw [h.raw, hqr], ?_⟩
    have := h.hb _ hcr q hq co qo hco hqo y hqr
    rw [hh] at this
    have hx : (toE E ex fe').creator = ex co := xop_of hco
    rw [hx]
    exact List.contains_iff_mem.1 this.symm
  · intro hd
    cases hdst : fe.2.1 with
    | atom y =>
      have hd' : (toE E ex fe).dst = .atom y := hdst
      obtain ⟨p, hp, hpr, hpp⟩ := (Proof.dead_iff hd').1 hd
      obtain ⟨q, hq, qo, hqo, rfl⟩ := (mem_exs h).1 hp
      obtain ⟨co, hco, -⟩ := h.look _ hcr
      refine ⟨fe, hfe, rfl, y, hdst, q, hq, qo, co, hqo, by rw [← h.raw, hpr], hco, ?_⟩
      rw [h.hb _ hcr q hq co qo hco hqo y (by rw [← h.raw, hpr])]
      have hx : (toE E ex fe).creator = ex co := xop_of hco
      rw [hx] at hpp
      exact List.contains_iff_mem.2 hpp
    | start =>
      have : (toE E ex fe).dst = .start := hdst
      simp [Edge.dead, this] at hd
    | stop =>
      have : (toE E ex fe).dst = .stop := hdst
      simp [Edge.dead, this] at hd

end

/-- The reference snapshot of a fast one. -/
def refS (E : Env) (ex : COp → Op) (s : FL) : LSnap := LSnap.apply (s.ops.map (xop E ex)) LSnap.empty

theorem fresh_nodup : ∀ {l P : List Op}, l.Nodup → (∀ o ∈ l, o ∉ P) → fresh l P = l
  | [], _, _, _ => rfl
  | o :: l, P, hnd, hP => by
    rw [fresh, if_neg (hP o (List.mem_cons_self ..))]
    rw [fresh_nodup (List.nodup_cons.1 hnd).2 (fun o' ho' hm => by
      rcases List.mem_append.1 hm with hm | hm
      · exact hP o' (List.mem_cons_of_mem _ ho') hm
      · exact (List.nodup_cons.1 hnd).1 (List.mem_singleton.1 hm ▸ ho'))]

section
variable {E : Env} {ex : COp → Op} {s : FL} (h : Ctx E ex s)
include h

theorem refS_ops : (refS E ex s).ops = s.ops.map (xop E ex) := by
  unfold refS
  rw [lsnap_apply_ops]
  simp only [LSnap.empty, List.nil_append]
  exact fresh_nodup (exs_nodup h) (by simp)

theorem refS_same : LSnap.Same (refS E ex s).g (canon (s.ops.map (xop E ex))) := by
  have := LSnap.inv_apply (s.ops.map (xop E ex)) LSnap.inv_empty
  unfold LSnap.Inv at this
  rw [← refS_ops h]
  exact this

theorem vert_iff (x : Nat) : x ∈ (refS E ex s).g.verts ↔ s.verts.contains x = true := by
  rw [(refS_same h).1, h.cons.verts]
  show x ∈ inserted _ ↔ _
  rw [Proof.mem_inserted]
  constructor
  · rintro ⟨p, hp, rfl, u, v, hr⟩
    obtain ⟨i, hi, o, ho, rfl⟩ := (mem_exs h).1 hp
    have hoid : o.id = i := by
      obtain ⟨o', ho', hid'⟩ := h.look i hi
      rw [ho] at ho'; cases ho'; exact hid'
    rw [h.id, hoid]
    exact ⟨hi, o, u, v, ho, by rw [← h.raw]; exact hr⟩
  · rintro ⟨hx, o, u, v, ho, hr⟩
    refine ⟨ex o, (mem_exs h).2 ⟨x, hx, o, ho, rfl⟩, ?_, u, v, by rw [h.raw, hr]⟩
    obtain ⟨o', ho', hid'⟩ := h.look x hx
    rw [ho] at ho'; cases ho'
    rw [h.id, hid']

theorem redge_iff (e : Edge) : e ∈ (refS E ex s).g.edges ↔ ∃ fe ∈ s.edgesRev, toE E ex fe = e := by
  rw [(refS_same h).2.1]
  exact mem_edges_exs h

theorem rdead {fe : FEdge} (hfe : fe ∈ s.edgesRev) : (refS E ex s).g.dead (toE E ex fe) = FL.deadE s fe := by
  rw [dead_eq h hfe, ← refS_ops h]
  apply LSnap.Same.dead
  · rw [refS_ops h]; exact refS_same h
  · rw [refS_ops h]; exact (mem_edges_exs h).2 ⟨fe, hfe, rfl⟩

theorem inc_corr (x : Nat) :
    (∀ fe ∈ s.incoming x, toE E ex fe ∈ (refS E ex s).g.incoming x) ∧
    (∀ e ∈ (refS E ex s).g.incoming x, ∃ fe ∈ s.incoming x, toE E ex fe = e) := by
  constructor
  · intro fe hfe
    obtain ⟨hfe, hd⟩ := (h.cons.inc x fe).1 hfe
    refine List.mem_filter.2 ⟨(redge_iff h _).2 ⟨fe, hfe, rfl⟩, ?_⟩
    show (fe.2.1 == Anchor.atom x) = true
    rw [hd]; simp
  · intro e he
    obtain ⟨he, hd⟩ := List.mem_filter.1 he
    obtain ⟨fe, hfe, rfl⟩ := (redge_iff h _).1 he
    refine ⟨fe, (h.cons.inc x fe).2 ⟨hfe, ?_⟩, rfl⟩
    have : fe.2.1 = Anchor.atom x := by simpa [toE] using hd
    exact this

theorem inc_any (x : Nat) {P : FEdge → Bool} {Q : Edge → Bool} (hPQ : ∀ fe ∈ s.edgesRev, P fe = Q (toE E ex fe)) :
    (s.incoming x).any P = ((refS E ex s).g.incoming x).any Q :=
  any_corr (toE E ex) (fun fe hfe => ⟨(inc_corr h x).1 fe hfe, hPQ fe ((h.cons.inc x fe).1 hfe).1⟩)
    (inc_corr h x).2

theorem inc_all (x : Nat) {P : FEdge → Bool} {Q : Edge → Bool} (hPQ : ∀ fe ∈ s.edgesRev, P fe = Q (toE E ex fe)) :
    (s.incoming x).all P = ((refS E ex s).g.incoming x).all Q :=
  all_corr (toE E ex) (fun fe hfe => ⟨(inc_corr h x).1 fe hfe, hPQ fe ((h.cons.inc x fe).1 hfe).1⟩)
    (inc_corr h x).2

theorem verts_contains (x : Nat) : (refS E ex s).g.verts.contains x = s.verts.contains x := by
  apply Bool.eq_iff_iff.2
  rw [List.contains_iff_mem, vert_iff h]

theorem alive_eq (x : Nat) : FL.alive s x = (refS E ex s).g.alive x := by
  unfold FL.alive G.alive
  rw [verts_contains h, inc_all h x (Q := fun e => !(refS E ex s).g.dead e) (fun fe hfe => by rw [rdead h hfe])]

theorem zombie_eq : FL.zombie s = (refS E ex s).g.zombie := by
  unfold FL.zombie G.zombie
  refine LSnap.any_congr_mem (fun x => ?_) (fun x _ => ?_)
  · rw [Std.TreeSet.mem_toList, Std.TreeSet.mem_iff_contains, vert_iff h]
  · rw [inc_any h x (Q := (refS E ex s).g.dead) (fun fe hfe => by rw [rdead h hfe]),
      inc_any h x (Q := fun e => !(refS E ex s).g.dead e) (fun fe hfe => by rw [rdead h hfe])]

end

/-! ## Ranks -/

theorem rankList_get : ∀ {L : List Nat} {i : Nat} {m : Std.HashMap Nat Nat}, L.Nodup →
    (∀ y ∈ L, m[y]? = none) → ∀ x, (FL.rankList L i m)[x]? = if x ∈ L then some (i + L.idxOf x) else m[x]?
  | [], _, _, _, _, x => by simp [FL.rankList]
  | y :: L, i, m, hnd, hm, x => by
    simp only [FL.rankList]
    have hyL := (List.nodup_cons.1 hnd).1
    rw [rankList_get (List.nodup_cons.1 hnd).2 (fun z hz => by
      rw [hm_insert, if_neg (show ¬ y = z from fun e => hyL (e ▸ hz))]; exact hm z (List.mem_cons_of_mem _ hz)), hm_insert]
    by_cases hxy : x = y
    · subst hxy; simp [hyL]
    · by_cases hx : x ∈ L
      · simp [hx, Ne.symm hxy, List.idxOf_cons, hxy]; omega
      · simp [hx, Ne.symm hxy, hxy]

theorem rankList_size : ∀ {L : List Nat} {i : Nat} {m : Std.HashMap Nat Nat}, L.Nodup →
    (∀ y ∈ L, m[y]? = none) → (FL.rankList L i m).size = m.size + L.length
  | [], _, _, _, _ => by simp [FL.rankList]
  | y :: L, i, m, hnd, hm => by
    simp only [FL.rankList]
    have hyL := (List.nodup_cons.1 hnd).1
    rw [rankList_size (List.nodup_cons.1 hnd).2 (fun z hz => by
      rw [hm_insert, if_neg (show ¬ y = z from fun e => hyL (e ▸ hz))]; exact hm z (List.mem_cons_of_mem _ hz)),
      Std.HashMap.size_insert]
    have : y ∉ m := by
      rw [Std.HashMap.mem_iff_contains, Std.HashMap.contains_eq_isSome_getElem?,
        hm y (List.mem_cons_self ..)]
      simp
    rw [if_neg this]; simp; omega

theorem rank_get {L : List Nat} (hnd : L.Nodup) (x : Nat) :
    (FL.rankList L 1 {})[x]? = if x ∈ L then some (L.idxOf x + 1) else none := by
  rw [rankList_get hnd (fun _ _ => Std.HashMap.getElem?_empty)]
  split
  · simp; omega
  · exact Std.HashMap.getElem?_empty

theorem rank_size {L : List Nat} (hnd : L.Nodup) : (FL.rankList L 1 {}).size = L.length := by
  rw [rankList_size hnd (fun _ _ => Std.HashMap.getElem?_empty)]
  simp [Std.HashMap.size_empty]

theorem rank_contains {L : List Nat} (hnd : L.Nodup) (x : Nat) :
    (FL.rankList L 1 {}).contains x = L.contains x := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, rank_get hnd]
  apply Bool.eq_iff_iff.2
  rw [List.contains_iff_mem]
  split <;> simp_all

theorem idxOf_atoms {x : Nat} : ∀ {L : List Nat}, x ∈ L →
    (L.map Anchor.atom ++ [Anchor.stop]).idxOf (.atom x) = L.idxOf x
  | y :: L, hx => by
    rw [List.map_cons, List.cons_append, List.idxOf_cons, List.idxOf_cons]
    by_cases hxy : y = x
    · subst hxy; simp
    · have hx' : x ∈ L := by
        rcases List.mem_cons.1 hx with h | h
        · exact absurd h.symm hxy
        · exact h
      simp [hxy, idxOf_atoms hx']

theorem idxOf_stop : ∀ {L : List Nat}, (L.map Anchor.atom ++ [Anchor.stop]).idxOf .stop = L.length
  | [] => by simp
  | y :: L => by
    rw [List.map_cons, List.cons_append, List.idxOf_cons, idxOf_stop]
    simp

theorem rankOf_full {L : List Nat} (hnd : L.Nodup) (a : Anchor) :
    FL.rankOf (FL.rankList L 1 {}) L.length a =
      if a ∈ (Anchor.start :: L.map Anchor.atom ++ [Anchor.stop]) then
        some ((Anchor.start :: L.map Anchor.atom ++ [Anchor.stop]).idxOf a) else none := by
  cases a with
  | start => simp [FL.rankOf]
  | stop =>
    simp only [FL.rankOf]
    rw [if_pos (by simp), List.cons_append, List.idxOf_cons,
      show (Anchor.start == Anchor.stop) = false from rfl, idxOf_stop]
    rfl
  | atom x =>
    simp only [FL.rankOf]
    rw [rank_get hnd]
    by_cases hx : x ∈ L
    · rw [if_pos hx, if_pos (by simp [hx]), List.cons_append, List.idxOf_cons,
        show (Anchor.start == Anchor.atom x) = false from rfl, idxOf_atoms hx]
      rfl
    · rw [if_neg hx, if_neg (by simp [hx])]

theorem rank_pred {L : List Nat} (hnd : L.Nodup) (a b : Anchor) :
    FL.rankLt (FL.rankList L 1 {}) L.length a b =
    ((Anchor.start :: L.map Anchor.atom ++ [Anchor.stop]).contains a &&
      (Anchor.start :: L.map Anchor.atom ++ [Anchor.stop]).contains b &&
      decide ((Anchor.start :: L.map Anchor.atom ++ [Anchor.stop]).idxOf a <
        (Anchor.start :: L.map Anchor.atom ++ [Anchor.stop]).idxOf b)) := by
  unfold FL.rankLt
  rw [rankOf_full hnd, rankOf_full hnd]
  by_cases ha : a ∈ (Anchor.start :: L.map Anchor.atom ++ [Anchor.stop]) <;>
    by_cases hb : b ∈ (Anchor.start :: L.map Anchor.atom ++ [Anchor.stop]) <;>
    simp only [ha, hb, if_true, if_false] <;> simp_all

/-! ## Chains -/

theorem chainOK_map {α β} {r : β → β → Bool} {f : α → β} :
    ∀ {l : List α}, chainOK r (l.map f) = chainOK (fun a b => r (f a) (f b)) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    simp only [List.map_cons, chainOK]
    rw [← List.map_cons, chainOK_map]

theorem chainOK_congr {α} {r r' : α → α → Bool} : ∀ {l : List α},
    (∀ P a b Q, l = P ++ a :: b :: Q → r a b = r' a b) → chainOK r l = chainOK r' l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, h => by
    simp only [chainOK]
    rw [h [] a b l rfl, chainOK_congr (l := b :: l) (fun P x y Q e => h (a :: P) x y Q (by rw [e]; rfl))]

theorem range_all {α} [Inhabited α] {F : α → α → Bool} : ∀ {l : List α},
    (List.range (l.length - 1)).all (fun k => F l[k]! l[k + 1]!) = chainOK F l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have : (a :: b :: l).length - 1 = (b :: l).length - 1 + 1 := by simp
    rw [this, List.range_succ_eq_map, List.all_cons, List.all_map]
    simp only [chainOK, List.getElem!_cons_zero, Nat.zero_add]
    congr 1
    rw [← range_all (l := b :: l)]
    apply List.all_congr rfl
    intro k
    simp [Function.comp_def, List.getElem!_cons_succ]

theorem withRank_le : ∀ {L : List Nat} {i : Nat} {p : Nat × Nat}, p ∈ FL.withRank L i → i ≤ p.2
  | [], _, _, h => by simp [FL.withRank] at h
  | y :: L, i, p, h => by
    simp only [FL.withRank, List.mem_cons] at h
    rcases h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (withRank_le h)

theorem withRank_mem : ∀ {L : List Nat} {i : Nat} {p : Nat × Nat}, L.Nodup → p ∈ FL.withRank L i →
    p.1 ∈ L ∧ p.2 = i + L.idxOf p.1
  | [], _, _, _, h => by simp [FL.withRank] at h
  | y :: L, i, p, hnd, h => by
    simp only [FL.withRank, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := withRank_mem (List.nodup_cons.1 hnd).2 h
      have hne : y ≠ p.1 := fun e => (List.nodup_cons.1 hnd).1 (e ▸ h1)
      refine ⟨List.mem_cons_of_mem _ h1, ?_⟩
      rw [h2, List.idxOf_cons]
      simp [hne]; omega

theorem withRank_pw : ∀ {L : List Nat} {i : Nat}, (FL.withRank L i).Pairwise (fun p q => p.2 < q.2)
  | [], _ => List.Pairwise.nil
  | y :: L, i => by
    simp only [FL.withRank]
    exact List.Pairwise.cons (fun q hq => withRank_le hq) withRank_pw

theorem withRank_fst {f : Nat → Bool} : ∀ {L : List Nat} {i : Nat},
    ((FL.withRank L i).filter fun p => f p.1).map Prod.fst = L.filter f
  | [], _ => rfl
  | y :: L, i => by
    simp only [FL.withRank, List.filter_cons]
    split <;> simp [withRank_fst]

theorem getElem!_mid {α} [Inhabited α] {P T : List α} {m : α} : (P ++ m :: T)[P.length]! = m := by
  simp [List.getElem!_eq_getElem?_getD]

/-! ## Segments -/

def stepF (s : FL) (R : Std.HashSet Nat) (y : Nat) : Std.HashSet Nat :=
  if (s.incoming y).any (fun e => R.contains (aKey e.1)) then R.insert (aKey (.atom y)) else R

theorem segLoop_eq {s : FL} {L : List Nat} : ∀ {M P Q : List Nat} {R : Std.HashSet Nat}, L = P ++ M ++ Q →
    FL.segLoop s L.toArray M.length P.length R = M.foldl (stepF s) R
  | [], _, _, _, _ => rfl
  | m :: M, P, Q, R, hL => by
    simp only [List.length_cons, FL.segLoop, List.foldl_cons]
    have hm : L.toArray[P.length]! = m := by
      rw [List.getElem!_toArray, hL, List.append_assoc, List.cons_append]; exact getElem!_mid
    rw [hm]
    have := segLoop_eq (s := s) (L := L) (M := M) (P := P ++ [m]) (Q := Q) (R := stepF s R m) (by rw [hL]; simp)
    rw [List.length_append, List.length_singleton] at this
    exact this

section
variable {E : Env} {ex : COp → Op} {s : FL} (h : Ctx E ex s)
include h

theorem into_eq (y : Nat) {RF : Std.HashSet Nat} {Rr : List Anchor}
    (hR : ∀ w, RF.contains (aKey w) = true ↔ w ∈ Rr) :
    (s.incoming y).any (fun e => RF.contains (aKey e.1)) = into (refS E ex s).g (.atom y) Rr := by
  unfold into
  refine inc_any h y (fun fe _ => ?_)
  apply Bool.eq_iff_iff.2
  rw [hR, List.contains_iff_mem]
  rfl

theorem fold_corr : ∀ {M : List Nat} {RF : Std.HashSet Nat} {Rr : List Anchor},
    (∀ w, RF.contains (aKey w) = true ↔ w ∈ Rr) →
    ∀ w, (M.foldl (stepF s) RF).contains (aKey w) = true ↔ w ∈ (M.map .atom).foldl (growR (refS E ex s).g) Rr
  | [], _, _, hR => hR
  | y :: M, RF, Rr, hR => by
    simp only [List.foldl_cons, List.map_cons]
    apply fold_corr
    intro w
    unfold stepF growR
    rw [into_eq h y hR]
    split
    · rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hR, List.mem_append,
        List.mem_singleton]
      constructor
      · rintro (e | e)
        · exact .inr (aKey_inj e).symm
        · exact .inl e
      · rintro (e | rfl)
        · exact .inr e
        · exact .inl rfl
    · exact hR w

theorem segReachF_eq {L : List Nat} (hnd : L.Nodup) {a b : Nat} (ha : a ∈ L) (hb : b ∈ L)
    (hab : L.idxOf a < L.idxOf b) :
    FL.segReachF s L.toArray (L.idxOf a + 1) (L.idxOf b + 1) =
      segReach (refS E ex s).g (Anchor.start :: L.map Anchor.atom ++ [Anchor.stop]) (.atom a) (.atom b) := by
  obtain ⟨P, T, rfl⟩ := List.append_of_mem ha
  have haP : a ∉ P := fun h' => (List.nodup_append.1 hnd).2.2 _ h' _ (List.mem_cons_self ..) rfl
  have hia : (P ++ a :: T).idxOf a = P.length := idx_head haP
  have hbT : b ∈ T := by
    rcases List.mem_append.1 hb with h' | h'
    · have := (mem_of_idx (V := a :: T)).1 h'; omega
    · rcases List.mem_cons.1 h' with h' | h'
      · subst h'; omega
      · exact h'
  obtain ⟨M, Q, rfl⟩ := List.append_of_mem hbT
  have hT := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).2
  have hbM : b ∉ M := fun h' => (List.nodup_append.1 hT).2.2 _ h' _ (List.mem_cons_self ..) rfl
  have hbP : b ∉ P := fun h' => by
    have := (mem_of_idx (V := a :: (M ++ b :: Q))).1 h'; omega
  have hba : b ≠ a := fun e => by subst e; omega
  have hbU : b ∉ P ++ a :: M := by
    simp only [List.mem_append, List.mem_cons, not_or]; exact ⟨hbP, hba, hbM⟩
  have hib : (P ++ a :: (M ++ b :: Q)).idxOf b = P.length + 1 + M.length := by
    have e : P ++ a :: (M ++ b :: Q) = (P ++ a :: M) ++ b :: Q := by simp
    rw [e, idx_head hbU]; simp; omega
  rw [hia, hib]
  unfold FL.segReachF
  have h1 : P.length + 1 + M.length + 1 - 1 - (P.length + 1) = M.length := by omega
  have h2 : (P ++ a :: (M ++ b :: Q)).toArray[P.length + 1 - 1]! = a := by
    rw [List.getElem!_toArray, Nat.add_sub_cancel]; exact getElem!_mid
  have h3 : (P ++ a :: (M ++ b :: Q)).toArray[P.length + 1 + M.length + 1 - 1]! = b := by
    rw [List.getElem!_toArray, Nat.add_sub_cancel]
    have e : P ++ a :: (M ++ b :: Q) = (P ++ a :: M) ++ b :: Q := by simp
    rw [e]
    have : P.length + 1 + M.length = (P ++ a :: M).length := by simp; omega
    rw [this]; exact getElem!_mid
  rw [h1, h2, h3]
  have hP1 : P.length + 1 = (P ++ [a]).length := by simp
  rw [hP1, segLoop_eq (Q := b :: Q) (by simp)]
  have hfull : Anchor.start :: (P ++ a :: (M ++ b :: Q)).map Anchor.atom ++ [Anchor.stop] =
      (Anchor.start :: P.map .atom) ++ Anchor.atom a ::
        (M.map .atom ++ Anchor.atom b :: (Q.map .atom ++ [Anchor.stop])) := by simp
  rw [segReach_def, hfull, seg_eq (by simpa using haP) (by simpa using hbM)]
  refine into_eq h b (fold_corr h (fun w => ?_))
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_singleton]
  simp only [Std.HashSet.contains_empty, Bool.false_eq_true, or_false]
  exact ⟨fun e => (aKey_inj e).symm, fun e => e ▸ rfl⟩

/-! ## The checks -/

theorem rankedOK_eq {L : List Nat} (hnd : L.Nodup) :
    FL.rankedOK s (FL.rankList L 1 {}) L.length =
      ranked (refS E ex s).g (Anchor.start :: L.map Anchor.atom ++ [Anchor.stop]) := by
  unfold FL.rankedOK ranked
  rw [rank_size hnd, beq_self_eq_true, Bool.true_and, decide_eq_true (Sound.full_nodup hnd), Bool.true_and]
  exact all_corr (toE E ex) (fun fe hfe => ⟨(redge_iff h _).2 ⟨fe, hfe, rfl⟩, rank_pred hnd _ _⟩)
    (fun e he => (redge_iff h e).1 he)

theorem vertsOK_eq {L : List Nat} (hnd : L.Nodup) :
    (s.verts.toList.all fun x => (FL.rankList L 1 {}).contains x) =
      (refS E ex s).g.verts.all (fun x => L.contains x) := by
  refine LSnap.all_congr_mem (fun x => ?_) (fun x _ => rank_contains hnd x)
  rw [Std.TreeSet.mem_toList, Std.TreeSet.mem_iff_contains, vert_iff h]

theorem filter_alive (L : List Nat) : L.filter (FL.alive s) = L.filter (refS E ex s).g.alive :=
  List.filter_congr fun x _ => alive_eq h x

theorem live_res (L : List Nat) :
    ((FL.liveOf s L.toArray).map (·.1)).toList = L.filter (refS E ex s).g.alive := by
  unfold FL.liveOf
  rw [Array.toList_map, List.toList_toArray, List.toList_toArray, withRank_fst, filter_alive h]

theorem chain_eq {L : List Nat} (hnd : L.Nodup) :
    FL.chainF s L.toArray (FL.liveOf s L.toArray) =
      chainOK (fun a b => segReach (refS E ex s).g (Anchor.start :: L.map Anchor.atom ++ [Anchor.stop])
        (.atom a) (.atom b)) (L.filter (refS E ex s).g.alive) := by
  unfold FL.chainF FL.liveOf
  simp only [List.size_toArray, List.getElem!_toArray, List.toList_toArray]
  have hr := range_all (l := (FL.withRank L 1).filter fun p => FL.alive s p.1)
    (F := fun p q => FL.segReachF s L.toArray p.2 q.2)
  try simp only at hr
  rw [hr, ← filter_alive h, ← withRank_fst (i := 1), chainOK_map]
  apply chainOK_congr
  intro P p q Q hPQ
  have hp : p ∈ (FL.withRank L 1).filter fun p => FL.alive s p.1 := by rw [hPQ]; simp
  have hq : q ∈ (FL.withRank L 1).filter fun p => FL.alive s p.1 := by rw [hPQ]; simp
  have hpw : ((FL.withRank L 1).filter fun p => FL.alive s p.1).Pairwise (fun p q => p.2 < q.2) :=
    withRank_pw.filter _
  rw [hPQ] at hpw
  have hlt : p.2 < q.2 := by
    have := (List.pairwise_append.1 hpw).2.1
    exact (List.pairwise_cons.1 this).1 q (List.mem_cons_self ..)
  obtain ⟨hpL, hp2⟩ := withRank_mem hnd (List.mem_filter.1 hp).1
  obtain ⟨hqL, hq2⟩ := withRank_mem hnd (List.mem_filter.1 hq).1
  have e1 : p.2 = L.idxOf p.1 + 1 := by omega
  have e2 : q.2 = L.idxOf q.1 + 1 := by omega
  show FL.segReachF s L.toArray p.2 q.2 = _
  rw [e1, e2]
  exact segReachF_eq h hnd hpL hqL (by omega)

omit h in
theorem rankedOK_bad {L : List Nat} (hnd : L.Nodup) {c z : Nat} (hfe : (Anchor.atom c, Anchor.atom z, c, true) ∈ s.edgesRev)
    (hsub : [z, c].Sublist L) : FL.rankedOK s (FL.rankList L 1 {}) L.length = false := by
  unfold FL.rankedOK
  have hall : (s.edgesRev.all fun e => FL.rankLt (FL.rankList L 1 {}) L.length e.1 e.2.1) = false := by
    apply Bool.eq_false_iff.2
    intro hall
    have := List.all_eq_true.1 hall _ hfe
    simp only at this
    rw [rank_pred hnd] at this
    have hz : z ∈ L := hsub.subset (by simp)
    have hc : c ∈ L := hsub.subset (by simp)
    have hlt := Sound.idxOf_lt_of_sublist hnd hsub
    rw [List.cons_append, List.idxOf_cons, List.idxOf_cons,
      show (Anchor.start == Anchor.atom c) = false from rfl,
      show (Anchor.start == Anchor.atom z) = false from rfl, idxOf_atoms hc, idxOf_atoms hz] at this
    simp at this
    omega
  rw [hall, Bool.and_false]

/-- **The indexed flatten is the reference flatten.** -/
theorem flatten_eq' : FL.flatten E s = LinesS.flatten (refS E ex s) := by
  have agree : ∀ c ∈ s.ops, Agree E (xop E ex c) c := by
    intro c hc
    obtain ⟨o, ho, hid⟩ := h.look c hc
    exact ⟨o, ho, hid, by rw [xop_of ho, h.id, hid], by rw [xop_of ho, h.raw]⟩
  unfold FL.flatten LinesS.flatten
  rw [zombie_eq h]
  split
  · rfl
  · rw [order_eq, refS_ops h]
    cases hp : placeRun (s.ops.map (xop E ex)) [] with
    | none =>
      cases hl : s.ops.foldlM (lstep E) [] with
      | none => rfl
      | some Lf =>
        obtain ⟨c, hc, o, y, z, ho, hr, hsub⟩ := run_fail (s := []) agree List.nodup_nil hp hl
        have hnd := (fold_sub (L := []) hl List.nodup_nil).2
        have hfe : (Anchor.atom c, Anchor.atom z, c, true) ∈ s.edgesRev :=
          (h.cons.edges _).2 ⟨c, hc, o, .atom y, .atom z, ho, hr, .inr rfl⟩
        simp only [Option.map_some]
        simp only [List.toList_toArray, List.size_toArray, rankedOK_bad hnd hfe hsub, Bool.false_and,
          Bool.false_eq_true, ite_false]
    | some st =>
      have hl : s.ops.foldlM (lstep E) [] = some st.ids := run_ok (s := []) agree hp
      have hnd := (fold_sub (L := []) hl List.nodup_nil).2
      rw [hl]
      simp only [Option.map_some]
      simp only [List.toList_toArray, List.size_toArray, rankedOK_eq h hnd, vertsOK_eq h hnd,
        chain_eq h hnd, live_res h]
      rfl

end

end Mochi.Impl.Fast.LP
