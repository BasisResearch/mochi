import Mochi.Impl.Fast.Proof.CompactAgree
import Mochi.Impl.Fast.Proof.Compact

/-!
# Flattening a compacted snapshot (C11): `CFLDenotesIff`

`FL.flatten` reads its candidate order off a replay of the snapshot's ops; a
compacted snapshot (`CFL`) carries the order instead. The proof separates the
order from the checks:

* `flattenL g L`: the checks of `LinesS.flatten` on a graph `g` over a given
  order `L`. It is sound for any order (`flattenL_sound`) and complete for any
  order in which every edge goes forward and which holds every line
  (`flattenL_complete`).
* `flattenOrd_eqA`: the fast checks over an order compute `flattenL` on any
  graph that agrees with the snapshot (`GraphAgree`) when the incoming index
  lists exactly the edges into each line (`IncOK`).
* The stored order of a compacted snapshot is the serial run of the history
  with the removed lines cut out (`compactOrd_list`). Every edge of the
  compacted graph is an edge or a path of the history's graph between kept
  lines (`Sim.sound`), so it goes forward in that order.
-/

namespace Mochi.Impl.Fast.LP

open Mochi.Lines Mochi.Lines.Incr Mochi.Impl.LinesS

/-! ## Flattening a graph over a given order -/

/-- The checks of `LinesS.flatten` on `g`, over the order `L`. -/
def flattenL (g : G) (L : List Nat) : Option Doc :=
  if g.zombie then none else
  if ranked g (full L) && g.verts.all (L.contains ·) &&
      chainOK (fun a b => segReach g (full L) (.atom a) (.atom b)) (L.filter g.alive)
  then some (L.filter g.alive) else none

theorem nodup_of_full {L : List Nat} (h : (full L).Nodup) : L.Nodup := by
  unfold full at h
  have h2 := (List.nodup_cons.1 h).2
  exact List.Pairwise.of_map Anchor.atom (fun _ _ h e => h (e ▸ rfl)) (List.nodup_append.1 h2).1

theorem flattenL_sound {g : G} {L : List Nat} {d : Doc} (h : flattenL g L = some d) : g.Denotes d := by
  unfold flattenL at h
  split at h
  · cases h
  · rename_i hz
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hrk, hv⟩, hch⟩ := hc
      have hnd := nodup_of_full (ranked_iff.1 hrk).1
      refine ⟨by simpa using hz, ?_, hnd.filter _, ?_, ?_⟩
      · intro x
        rw [List.mem_filter]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        have hx : g.verts.contains x = true := by
          unfold G.alive at h; exact (Bool.and_eq_true _ _ ▸ h).1
        exact List.contains_iff_mem.1 (List.all_eq_true.1 hv x (List.contains_iff_mem.1 hx))
      · exact chainOK_pairwise (r := fun a b => segReach g (full L) (.atom a) (.atom b))
          (R := fun a b => g.Reach (.atom a) (.atom b))
          (fun _ _ h => segReach_sound h) (fun _ _ _ h₁ h₂ => .trans h₁ h₂) hch
      · intro x _ hxx
        have := (reach_ranked hrk hxx).2.2
        omega
    · cases h

theorem flattenL_complete {g : G} {L : List Nat} {d : Doc} (hd : g.Denotes d)
    (hrk : ranked g (full L) = true) (hv : ∀ x ∈ g.verts, x ∈ L) : flattenL g L = some d := by
  obtain ⟨hz, hmem, hnd, hpw, -⟩ := hd
  have hfn := (ranked_iff.1 hrk).1
  have hverts : g.verts.all (L.contains ·) = true :=
    List.all_eq_true.2 fun x hx => List.contains_iff_mem.2 (hv x hx)
  have hal : ∀ x, g.alive x = true → x ∈ L := by
    intro x h
    have hx : g.verts.contains x = true := by
      unfold G.alive at h; exact (Bool.and_eq_true _ _ ▸ h).1
    exact hv x (List.contains_iff_mem.1 hx)
  have hd' : L.filter g.alive = d := by
    refine (eq_of_pairwise (R := fun a b => g.Reach (.atom a) (.atom b)) hnd
      ((nodup_of_full hfn).filter _) ?_ hpw ?_).symm
    · intro x
      rw [hmem, List.mem_filter]
      exact ⟨fun h => ⟨hal x h, h⟩, fun h => h.2⟩
    · refine List.pairwise_iff_forall_sublist.2 fun {a b} hab hba => ?_
      have hS : [a, b].Sublist L := hab.trans List.filter_sublist
      have hF : [Anchor.atom a, .atom b].Sublist (full L) := by
        unfold full
        exact ((hS.map Anchor.atom).trans (List.sublist_append_left _ _)).cons _
      have := Sound.idxOf_lt_of_sublist hfn hF
      have := (reach_ranked hrk hba).2.2
      omega
  unfold flattenL
  rw [if_neg (by simp [hz]), hd', if_pos]
  simp only [hrk, hverts, Bool.and_self, Bool.true_and]
  exact chainOK_of (hpw.imp fun h => segReach_complete hrk h)

/-! ## The fast checks over an order -/

/-- The incoming index lists exactly the edges into each line. -/
def IncOK (s : FL) : Prop := ∀ y fe, fe ∈ s.inc.getD y [] ↔ fe ∈ s.edgesRev ∧ fe.2.1 = .atom y

theorem tri_fwd {s : FL} {g : G} (hA : GraphAgree s g) {fe : FEdge} (hfe : fe ∈ s.edgesRev) :
    ∃ e ∈ g.edges, e.src = fe.1 ∧ e.dst = fe.2.1 ∧ g.dead e = s.deadE fe := by
  have := (hA.2.1 (fe.1, fe.2.1, s.deadE fe)).1 (List.mem_map.2 ⟨fe, hfe, rfl⟩)
  obtain ⟨e, he, ht⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at ht
  exact ⟨e, he, ht.1, ht.2.1, ht.2.2⟩

theorem tri_bwd {s : FL} {g : G} (hA : GraphAgree s g) {e : Edge} (he : e ∈ g.edges) :
    ∃ fe ∈ s.edgesRev, fe.1 = e.src ∧ fe.2.1 = e.dst ∧ s.deadE fe = g.dead e := by
  have := (hA.2.1 (e.src, e.dst, g.dead e)).2 (List.mem_map.2 ⟨e, he, rfl⟩)
  obtain ⟨fe, hfe, ht⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at ht
  exact ⟨fe, hfe, ht.1, ht.2.1, ht.2.2⟩

section
variable {s : FL} {g : G} (hi : IncOK s) (hA : GraphAgree s g)

include hA in
theorem rankedOK_eqA {L : List Nat} (hnd : L.Nodup) :
    FL.rankedOK s (FL.rankList L 1 {}) L.length = ranked g (full L) := by
  unfold FL.rankedOK ranked full
  rw [rank_size hnd, beq_self_eq_true, Bool.true_and, decide_eq_true (Sound.full_nodup hnd), Bool.true_and]
  apply Bool.eq_iff_iff.2
  simp only [List.all_eq_true]
  constructor
  · intro h e he
    obtain ⟨fe, hfe, h1, h2, -⟩ := tri_bwd hA he
    have := h fe hfe
    rw [rank_pred hnd, h1, h2] at this
    exact this
  · intro h fe hfe
    obtain ⟨e, he, h1, h2, -⟩ := tri_fwd hA hfe
    rw [rank_pred hnd, ← h1, ← h2]
    exact h e he

include hA in
theorem vertsOK_eqA {L : List Nat} (hnd : L.Nodup) :
    (s.verts.toList.all fun x => (FL.rankList L 1 {}).contains x) = g.verts.all (fun x => L.contains x) := by
  refine LSnap.all_congr_mem (fun x => ?_) (fun x _ => rank_contains hnd x)
  rw [Std.TreeSet.mem_toList, Std.TreeSet.mem_iff_contains]
  exact hA.1 x

include hi hA in
theorem into_eqA (y : Nat) {RF : Std.HashSet Nat} {Rr : List Anchor}
    (hR : ∀ w, RF.contains (aKey w) = true ↔ w ∈ Rr) :
    (s.incoming y).any (fun e => RF.contains (aKey e.1)) = into g (.atom y) Rr := by
  apply Bool.eq_iff_iff.2
  rw [into_iff, List.any_eq_true]
  constructor
  · rintro ⟨fe, hfe, hr⟩
    obtain ⟨hfe, hd⟩ := (hi y fe).1 hfe
    obtain ⟨e, he, h1, h2, -⟩ := tri_fwd hA hfe
    exact ⟨e, he, h2.trans hd, h1 ▸ (hR _).1 hr⟩
  · rintro ⟨e, he, hd, hr⟩
    obtain ⟨fe, hfe, h1, h2, -⟩ := tri_bwd hA he
    exact ⟨fe, (hi y fe).2 ⟨hfe, h2.trans hd⟩, (hR _).2 (h1 ▸ hr)⟩

include hi hA in
theorem fold_corrA : ∀ {M : List Nat} {RF : Std.HashSet Nat} {Rr : List Anchor},
    (∀ w, RF.contains (aKey w) = true ↔ w ∈ Rr) →
    ∀ w, (M.foldl (stepF s) RF).contains (aKey w) = true ↔ w ∈ (M.map .atom).foldl (growR g) Rr
  | [], _, _, hR => hR
  | y :: M, RF, Rr, hR => by
    simp only [List.foldl_cons, List.map_cons]
    apply fold_corrA
    intro w
    unfold stepF growR
    rw [into_eqA hi hA y hR]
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

include hi hA in
theorem segReachF_eqA {L : List Nat} (hnd : L.Nodup) {a b : Nat} (ha : a ∈ L) (hb : b ∈ L)
    (hab : L.idxOf a < L.idxOf b) :
    FL.segReachF s L.toArray (L.idxOf a + 1) (L.idxOf b + 1) = segReach g (full L) (.atom a) (.atom b) := by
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
  have hfull : full (P ++ a :: (M ++ b :: Q)) =
      (Anchor.start :: P.map .atom) ++ Anchor.atom a ::
        (M.map .atom ++ Anchor.atom b :: (Q.map .atom ++ [Anchor.stop])) := by simp [full]
  rw [segReach_def, hfull, seg_eq (by simpa using haP) (by simpa using hbM)]
  refine into_eqA hi hA b (fold_corrA hi hA (fun w => ?_))
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_singleton]
  simp only [Std.HashSet.contains_empty, Bool.false_eq_true, or_false]
  exact ⟨fun e => (aKey_inj e).symm, fun e => e ▸ rfl⟩

include hA in
theorem filter_aliveA (L : List Nat) : L.filter (FL.alive s) = L.filter g.alive :=
  List.filter_congr fun x _ => hA.2.2.2.1 x

include hA in
theorem live_resA (L : List Nat) :
    ((FL.liveOf s L.toArray).map (·.1)).toList = L.filter g.alive := by
  unfold FL.liveOf
  rw [Array.toList_map, List.toList_toArray, List.toList_toArray, withRank_fst, filter_aliveA hA]

include hi hA in
theorem chain_eqA {L : List Nat} (hnd : L.Nodup) :
    FL.chainF s L.toArray (FL.liveOf s L.toArray) =
      chainOK (fun a b => segReach g (full L) (.atom a) (.atom b)) (L.filter g.alive) := by
  unfold FL.chainF FL.liveOf
  simp only [List.size_toArray, List.getElem!_toArray, List.toList_toArray]
  have hr := range_all (l := (FL.withRank L 1).filter fun p => FL.alive s p.1)
    (F := fun p q => FL.segReachF s L.toArray p.2 q.2)
  try simp only at hr
  rw [hr, ← filter_aliveA hA, ← withRank_fst (i := 1), chainOK_map]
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
  exact segReachF_eqA hi hA hnd hpL hqL (by omega)

include hi hA in
/-- **The fast checks over an order are the reference checks** on any graph
that agrees with the snapshot. -/
theorem flattenOrd_eqA {L : List Nat} (hnd : L.Nodup) :
    FL.flattenOrd s (some L.toArray) = flattenL g L := by
  unfold FL.flattenOrd flattenL
  rw [hA.2.2.2.2]
  by_cases hz : g.zombie = true
  · rw [if_pos hz, if_pos hz]
  · rw [if_neg hz, if_neg hz]
    simp only [List.toList_toArray, List.size_toArray, rankedOK_eqA hA hnd, vertsOK_eqA hA hnd,
      chain_eqA hi hA hnd, live_resA hA]

end

/-! ## The kept serial run -/

theorem ofList_go_pres : ∀ (a : Anchor) (l : List Nat) (m : Std.HashMap Nat Nat) (k : Nat),
    k ≠ aKey a → k ∉ l.map (· + 2) → (FL.ofList.go a l m)[k]? = m[k]?
  | a, [], m, k, hk, _ => by
    simp only [FL.ofList.go]; rw [hm_insert, if_neg (Ne.symm hk)]
  | a, y :: l, m, k, hk, hl => by
    simp only [FL.ofList.go]
    have hy : k ≠ y + 2 := fun e => hl (by simp [e])
    have hl' : k ∉ l.map (· + 2) := fun h => hl (List.mem_cons_of_mem _ h)
    rw [ofList_go_pres (.atom y) l _ k (by simpa [aKey] using hy) hl', hm_insert, if_neg (Ne.symm hk)]

theorem ofList_go_chain : ∀ (a : Anchor) (l : List Nat) (m : Std.HashMap Nat Nat),
    (aKey a :: (l.map (· + 2) ++ [1])).Nodup →
    Chain (FL.ofList.go a l m) (aKey a :: (l.map (· + 2) ++ [1]))
  | a, [], m, _ => by
    refine ⟨?_, trivial⟩
    simp only [FL.ofList.go]; rw [hm_insert, if_pos rfl]; rfl
  | a, y :: l, m, hnd => by
    have h1 := (List.nodup_cons.1 hnd).1
    have h2 := (List.nodup_cons.1 hnd).2
    simp only [List.map_cons, List.cons_append, List.mem_cons, not_or] at h1 h2
    refine ⟨?_, ?_⟩
    · simp only [FL.ofList.go]
      rw [ofList_go_pres (.atom y) l _ _ (by simpa [aKey] using h1.1)
        (fun h => h1.2 (List.mem_append_left _ h)), hm_insert, if_pos rfl]
    · simp only [FL.ofList.go]
      have := ofList_go_chain (.atom y) l (m.insert (aKey a) (y + 2)) (by simpa [aKey] using h2)
      simpa [aKey] using this

theorem ofList_oinv {L : List Nat} (hnd : L.Nodup) : OInv (FL.ofList L) L := by
  refine ⟨?_, fun y => ?_, hnd, rfl⟩
  · exact ofList_go_chain .start L {} (keys_nodup hnd)
  · show (L.foldl (fun (p : Std.HashSet Nat) y => p.insert y) {}).contains y = L.contains y
    apply Bool.eq_iff_iff.2
    rw [CA.cX_fold, List.contains_iff_mem]
    simp

theorem ordList_of_oinv {st : FL.OrdSt} {L : List Nat} (h : OInv st L) : FL.ordList st = L.toArray := by
  obtain ⟨hch, -, -, hsz⟩ := h
  unfold FL.ordList
  have h0 : st.next.getD (aKey .start) (aKey .stop) = (L.map (· + 2) ++ [1]).headD 1 := by
    rw [hm_getD]
    show (st.next[0]?).getD 1 = _
    unfold keys at hch
    cases L with
    | nil => rw [hch.1]; rfl
    | cons z L => rw [hch.1]; rfl
  rw [h0, hsz, walk_eq #[] (by omega) (by
    unfold keys at hch
    cases L with
    | nil => trivial
    | cons z L => exact hch.2)]
  simp

theorem cX_contains (Xl : List Nat) (y : Nat) : (CA.cX Xl).contains y = Xl.contains y :=
  Bool.eq_iff_iff.2 (by rw [CA.cX_mem, List.contains_iff_mem])

/-- Splicing removed lines out of the serial run cuts them out of its list. -/
theorem compactOrd_list {st : FL.OrdSt} {L : List Nat} (h : OInv st L) (Xl : List Nat) :
    FL.ordList (FL.compactOrd Xl st) = (L.filter fun y => !Xl.contains y).toArray := by
  have hf : (L.filter fun y => !(CA.cX Xl).contains y) = L.filter fun y => !Xl.contains y :=
    List.filter_congr fun y _ => by rw [cX_contains]
  unfold FL.compactOrd
  rw [ordList_of_oinv h, List.toList_toArray, ordList_of_oinv (ofList_oinv (h.2.2.1.filter _))]
  exact congrArg List.toArray hf

/-! ## Orders and filtering -/

theorem pair_sublist_of_idx {α} [DecidableEq α] : ∀ {l : List α} {a b : α}, b ∈ l →
    l.idxOf a < l.idxOf b → [a, b].Sublist l
  | [], _, _, hb, _ => absurd hb List.not_mem_nil
  | x :: l, a, b, hb, h => by
    by_cases hxa : x = a
    · subst hxa
      have hbx : b ≠ x := by rintro rfl; simp at h
      have hbl : b ∈ l := (List.mem_cons.1 hb).resolve_left hbx
      exact (List.singleton_sublist.2 hbl).cons₂ x
    · have hxb : x ≠ b := by rintro rfl; simp at h
      rw [List.idxOf_cons, List.idxOf_cons] at h
      simp only [beq_iff_eq, hxa, hxb, if_false] at h
      have hbl : b ∈ l := (List.mem_cons.1 hb).resolve_left (Ne.symm hxb)
      exact (pair_sublist_of_idx hbl (by omega)).cons x

theorem full_filter (L Xl : List Nat) :
    (full L).filter (fun a => !inX Xl a) = full (L.filter fun y => !Xl.contains y) := by
  simp [full, List.filter_map, Function.comp_def, inX]

/-! ## The theorem -/

/-- **A compacted snapshot flattens to what the history denotes.** -/
theorem cfl_denotes_iff : CFLDenotesIff := by
  intro E ex ops Xl d hh hm hX
  have hA := compact_agree E ex ops Xl hh hm hX
  have hc := ctx_canonF hh hm
  have hxop := canonF_xop hh hm
  generalize canonF E ops = s at hA hc hxop ⊢
  obtain ⟨st, hst, hfn, hids, hfwd⟩ := placeRun_hist hh
  have agree : ∀ c ∈ s.ops, Agree E (xop E ex c) c := by
    intro c hcs
    obtain ⟨o, ho, hid⟩ := hc.look c hcs
    exact ⟨o, ho, hid, by rw [xop_of ho, hc.id, hid], by rw [xop_of ho, hc.raw]⟩
  have hl : s.ops.foldlM (lstep E) [] = some st.ids := run_ok (s := []) agree (by rw [hxop]; exact hst)
  have hnd : st.ids.Nodup := ids_nodup_of_full hfn
  rcases fold_sim (E := E) (l := s.ops) oinv_init with ⟨-, h2⟩ | ⟨st', L', h1, h2, h3⟩
  · rw [hl] at h2; cases h2
  · rw [hl] at h2
    obtain rfl := Option.some.inj h2
    have hord : ((CFL.ofFL E s).compact Xl).flatten =
        (s.compact Xl).flattenOrd (some (st.ids.filter fun y => !Xl.contains y).toArray) := by
      unfold CFL.flatten CFL.compact CFL.ofFL
      simp only [h1, Option.map_some]
      rw [compactOrd_list h3 Xl]
    rw [hord, flattenOrd_eqA (compact_inc Xl s) hA (hnd.filter _)]
    refine Iff.trans ?_ (compact_denotes_iff ops Xl d hh hX)
    have S := compact_sim hh hX
    have hrk0 : ranked (canon ops) st.full = true := by
      refine ranked_iff.2 ⟨hfn, fun e he => ?_⟩
      have hs := hfwd e he
      exact ⟨hs.subset (by simp), hs.subset (by simp), Sound.idxOf_lt_of_sublist hfn hs⟩
    refine ⟨flattenL_sound, fun hd => flattenL_complete hd ?_ ?_⟩
    · refine ranked_iff.2 ⟨Sound.full_nodup (hnd.filter _), fun e he => ?_⟩
      obtain ⟨hs1, hd1, hr, -⟩ := S.sound e he
      obtain ⟨ha, -, hlt⟩ := reach_ranked hrk0 hr
      have hb : e.dst ∈ st.full := (reach_ranked hrk0 hr).2.1
      have hsub : [e.src, e.dst].Sublist (full st.ids) := pair_sublist_of_idx hb hlt
      have hsub' := hsub.filter (fun a => !inX Xl a)
      rw [full_filter] at hsub'
      have hpair : [e.src, e.dst].filter (fun a => !inX Xl a) = [e.src, e.dst] := by
        simp [hs1, hd1]
      rw [hpair] at hsub'
      exact ⟨hsub'.subset (by simp), hsub'.subset (by simp),
        Sound.idxOf_lt_of_sublist (Sound.full_nodup (hnd.filter _)) hsub'⟩
    · intro x hx
      obtain ⟨hx1, hx2⟩ := (S.verts x).1 hx
      refine List.mem_filter.2 ⟨(hids x).2 hx1, ?_⟩
      simpa using hx2

end Mochi.Impl.Fast.LP

