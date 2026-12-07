import Mochi.Impl.Fast.Lines
import Mochi.Lines.Proof.Swap

/-!
# The linked-list serial run

`FL.order` runs the ops on a linked list (`OrdSt`). It is the list run
`lstep` (insert right after the up-context, no `i < j` check) read off the
list (`order_eq`). Against the reference fixed placement `place`:

* where `placeRun` succeeds, the list run succeeds with the same ids
  (`run_ok`);
* where `placeRun` fails but the list run succeeds, some insert `c` with
  down-context `z` ends up after `z` (`run_fail`), so the ranking check fails.
-/

namespace Mochi.Impl.Fast.LP

open Mochi.Lines Mochi.Impl.LinesS

/-! ## The list run -/

def posA (L : List Nat) : Anchor → Nat
  | .start => 0
  | .atom y => L.idxOf y + 1
  | .stop => L.length + 1

def okU (L : List Nat) : Anchor → Bool
  | .atom y => L.contains y
  | .start => true
  | .stop => false

def okV (L : List Nat) : Anchor → Bool
  | .atom y => L.contains y
  | .stop => true
  | .start => false

def lstep (E : Env) (L : List Nat) (i : Nat) : Option (List Nat) :=
  match E.ops[i]? with
  | none => none
  | some o =>
    match o.raw with
    | .ins u v =>
      if L.contains o.id then none else
      if !(okU L u && okV L v) then none else some (insertAt o.id (posA L u) L)
    | .del x => if L.contains x then some L else none

/-! ## Linked lists -/

def Chain (next : Std.HashMap Nat Nat) : List Nat → Prop
  | a :: b :: l => next[a]? = some b ∧ Chain next (b :: l)
  | _ => True

theorem chain_congr {next next' : Std.HashMap Nat Nat} :
    ∀ {S : List Nat}, Chain next S → (∀ x ∈ S, next'[x]? = next[x]?) → Chain next' S
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: l, ⟨h1, h2⟩, h => ⟨(h a (List.mem_cons_self ..)).trans h1,
      chain_congr h2 fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem chain_get {next : Std.HashMap Nat Nat} {a b : Nat} {Q : List Nat} :
    ∀ {P : List Nat}, Chain next (P ++ a :: b :: Q) → next[a]? = some b
  | [], h => h.1
  | [_], h => h.2.1
  | _ :: c :: P, h => chain_get (P := c :: P) h.2

theorem hm_insert {m : Std.HashMap Nat Nat} {k a v : Nat} :
    (m.insert k v)[a]? = if k = a then some v else m[a]? := by
  rw [Std.HashMap.getElem?_insert]; simp

theorem hm_getD {m : Std.HashMap Nat Nat} {a f : Nat} : m.getD a f = (m[a]?).getD f :=
  Std.HashMap.getD_eq_getD_getElem?

theorem chain_insert {next : Std.HashMap Nat Nat} {a b c : Nat} {Q : List Nat} :
    ∀ {P : List Nat}, Chain next (P ++ a :: b :: Q) → (P ++ a :: b :: Q).Nodup → c ∉ P ++ a :: b :: Q →
    Chain ((next.insert a c).insert c b) (P ++ a :: c :: b :: Q)
  | [], h, hnd, hc => by
    have hac : a ≠ c := fun e => hc (e ▸ List.mem_cons_self ..)
    refine ⟨?_, ?_, ?_⟩
    · rw [hm_insert, if_neg (Ne.symm hac), hm_insert, if_pos rfl]
    · rw [hm_insert, if_pos rfl]
    · refine chain_congr h.2 fun x hx => ?_
      have hxc : c ≠ x := fun e => hc (e ▸ List.mem_cons_of_mem _ hx)
      have hxa : a ≠ x := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hx)
      rw [hm_insert, if_neg hxc, hm_insert, if_neg hxa]
  | p :: P, h, hnd, hc => by
    have hpa : p ≠ a := fun e => (List.nodup_cons.1 hnd).1 (by rw [e]; simp)
    have hpc : c ≠ p := fun e => hc (e ▸ List.mem_cons_self ..)
    have ih := chain_insert (P := P) (by
        cases P with
        | nil => exact h.2
        | cons _ _ => exact h.2) (List.nodup_cons.1 hnd).2 (fun h' => hc (List.mem_cons_of_mem _ h'))
    cases P with
    | nil =>
      refine ⟨?_, ih⟩
      rw [hm_insert, if_neg hpc, hm_insert, if_neg (Ne.symm hpa)]; exact h.1
    | cons q P =>
      refine ⟨?_, ih⟩
      rw [hm_insert, if_neg hpc, hm_insert, if_neg (Ne.symm hpa)]; exact h.1

/-- The keys of the linked list of `L`. -/
def keys (L : List Nat) : List Nat := 0 :: L.map (· + 2) ++ [1]

theorem walk_eq {next : Std.HashMap Nat Nat} : ∀ {L : List Nat} {f : Nat} (out : Array Nat),
    L.length < f → Chain next (L.map (· + 2) ++ [1]) →
    FL.walk next f ((L.map (· + 2) ++ [1]).headD 1) out = out ++ L.toArray
  | [], f + 1, out, _, _ => by simp [FL.walk]
  | y :: L, f + 1, out, hf, h => by
    simp only [List.map_cons, List.cons_append, List.headD_cons, FL.walk]
    rw [if_neg (by omega)]
    have h1 : next.getD (y + 2) (aKey .stop) = (L.map (· + 2) ++ [1]).headD 1 := by
      rw [hm_getD]
      cases L with
      | nil => rw [h.1]; rfl
      | cons z L => rw [h.1]; rfl
    rw [h1, walk_eq _ (by simp at hf; omega) (by
      cases L with
      | nil => trivial
      | cons z L => exact h.2)]
    simp

/-! ## Simulation of `ordStep` by `lstep` -/

def OInv (st : FL.OrdSt) (L : List Nat) : Prop :=
  Chain st.next (keys L) ∧ (∀ y, st.present.contains y = L.contains y) ∧ L.Nodup ∧ st.size = L.length

theorem oinv_init : OInv {} [] := by
  refine ⟨?_, fun y => ?_, List.nodup_nil, rfl⟩
  · refine ⟨?_, trivial⟩
    show (({} : Std.HashMap Nat Nat).insert 0 1)[0]? = some 1
    rw [hm_insert, if_pos rfl]
  · show (({} : Std.HashSet Nat)).contains y = _
    simp

theorem keys_nodup {L : List Nat} (h : L.Nodup) : (keys L).Nodup := by
  unfold keys
  refine List.nodup_cons.2 ⟨by simp, List.nodup_append.2 ⟨?_, by simp, by simp⟩⟩
  exact List.pairwise_map.2 (h.imp fun hne e => hne (by omega))

theorem insertAt_succ_mid {c y : Nat} {L1 L2 : List Nat} :
    insertAt c (L1.length + 1) (L1 ++ y :: L2) = L1 ++ y :: c :: L2 := by
  have := SwapProof.insertAt_append c (L1 ++ [y]) L2
  simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at this
  exact this

theorem idxOf_mid {y : Nat} {L1 L2 : List Nat} (h : y ∉ L1) : (L1 ++ y :: L2).idxOf y = L1.length :=
  idx_head h

theorem oinv_ins {st : FL.OrdSt} {L : List Nat} {u : Anchor} {c : Nat} (h : OInv st L)
    (hc : L.contains c = false) (hu : okU L u = true) :
    OInv ⟨(st.next.insert (aKey u) (c + 2)).insert (c + 2) (st.next.getD (aKey u) (aKey .stop)),
      st.present.insert c, st.size + 1⟩ (insertAt c (posA L u) L) := by
  obtain ⟨hch, hp, hnd, hsz⟩ := h
  have hcL : c ∉ L := fun h' => by rw [List.contains_iff_mem.2 h'] at hc; cases hc
  have hc2 : c + 2 ∉ keys L := by simp [keys, hcL]
  have hnd' := SwapProof.nodup_insertAt (m := posA L u) hcL hnd
  refine ⟨?_, fun y => ?_, hnd', ?_⟩
  · cases u with
    | stop => cases hu
    | start =>
      have hk : keys L = [] ++ 0 :: (L.map (· + 2) ++ [1]) := rfl
      obtain ⟨b, Q, hbQ⟩ : ∃ b Q, L.map (· + 2) ++ [1] = b :: Q := by
        cases L <;> exact ⟨_, _, rfl⟩
      rw [hk, hbQ] at hch hc2
      have hb := chain_get hch
      have hn : st.next.getD (aKey .start) (aKey .stop) = b := by rw [hm_getD]; simp [aKey, hb]
      rw [hn]
      have hnd2 := keys_nodup hnd
      rw [hk, hbQ] at hnd2
      have := chain_insert hch hnd2 hc2
      show Chain _ (keys (c :: L))
      have hk' : keys (c :: L) = [] ++ 0 :: (c + 2) :: b :: Q := by
        simp only [keys, List.map_cons, List.cons_append, ← hbQ]; rfl
      rw [hk']
      exact this
    | atom y =>
      have hy : y ∈ L := List.contains_iff_mem.1 hu
      obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hy
      have hy1 : y ∉ L1 := fun h' =>
        (List.nodup_append.1 hnd).2.2 _ h' _ (List.mem_cons_self ..) rfl
      have hk : keys (L1 ++ y :: L2) = (0 :: L1.map (· + 2)) ++ (y + 2) :: (L2.map (· + 2) ++ [1]) := by
        simp [keys]
      obtain ⟨b, Q, hbQ⟩ : ∃ b Q, L2.map (· + 2) ++ [1] = b :: Q := by
        cases L2 <;> exact ⟨_, _, rfl⟩
      rw [hk, hbQ] at hch hc2
      have hb := chain_get hch
      have hn : st.next.getD (aKey (.atom y)) (aKey .stop) = b := by rw [hm_getD]; simp [aKey, hb]
      rw [hn]
      have hnd2 := keys_nodup hnd
      rw [hk, hbQ] at hnd2
      have := chain_insert hch hnd2 hc2
      have hpos : posA (L1 ++ y :: L2) (.atom y) = L1.length + 1 := by
        simp only [posA, idxOf_mid hy1]
      rw [hpos, insertAt_succ_mid]
      have hk' : keys (L1 ++ y :: c :: L2) = (0 :: L1.map (· + 2)) ++ (y + 2) :: (c + 2) :: b :: Q := by
        simp only [keys, List.map_append, List.map_cons, ← hbQ]; simp
      rw [hk']
      exact this
  · show (st.present.insert c).contains y = _
    rw [Std.HashSet.contains_insert, hp]
    apply Bool.eq_iff_iff.2
    rw [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.contains_iff_mem, SwapProof.mem_insertAt]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩
  · show st.size + 1 = _
    rw [hsz, Sound.insertAt_eq]
    simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
    omega

theorem ordStep_sim {E : Env} {st : FL.OrdSt} {L : List Nat} (h : OInv st L) (i : Nat) :
    (FL.ordStep E st i = none ∧ lstep E L i = none) ∨
      ∃ st' L', FL.ordStep E st i = some st' ∧ lstep E L i = some L' ∧ OInv st' L' := by
  have hp := h.2.1
  unfold FL.ordStep lstep
  cases E.ops[i]? with
  | none => exact .inl ⟨rfl, rfl⟩
  | some o =>
    simp only
    cases o.raw with
    | del x =>
      simp only [hp]
      split
      · exact .inr ⟨st, L, rfl, rfl, h⟩
      · exact .inl ⟨rfl, rfl⟩
    | ins u v =>
      simp only [hp]
      split
      · exact .inl ⟨rfl, rfl⟩
      · rename_i hc
        have hU : FL.okUp st.present u = okU L u := by cases u <;> simp [FL.okUp, okU, hp]
        have hV : FL.okDown st.present v = okV L v := by cases v <;> simp [FL.okDown, okV, hp]
        rw [hU, hV]
        split
        · exact .inl ⟨rfl, rfl⟩
        · rename_i hok
          refine .inr ⟨_, _, rfl, rfl, oinv_ins h (by simpa using hc) ?_⟩
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hok
          exact hok.1

theorem fold_sim {E : Env} : ∀ {l : List Nat} {st : FL.OrdSt} {L : List Nat}, OInv st L →
    (l.foldlM (FL.ordStep E) st = none ∧ l.foldlM (lstep E) L = none) ∨
      ∃ st' L', l.foldlM (FL.ordStep E) st = some st' ∧ l.foldlM (lstep E) L = some L' ∧ OInv st' L'
  | [], st, L, h => .inr ⟨st, L, rfl, rfl, h⟩
  | i :: l, st, L, h => by
    simp only [List.foldlM_cons]
    rcases ordStep_sim (E := E) h i with ⟨h1, h2⟩ | ⟨st', L', h1, h2, h3⟩
    · rw [h1, h2]; exact .inl ⟨rfl, rfl⟩
    · rw [h1, h2]; exact fold_sim h3

/-- `order` is the list run, read off. -/
theorem order_eq (E : Env) (s : FL) : FL.order E s = (s.ops.foldlM (lstep E) []).map List.toArray := by
  unfold FL.order
  rcases fold_sim (E := E) (l := s.ops) oinv_init with ⟨h1, h2⟩ | ⟨st, L, h1, h2, h3⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    simp only [Option.map_some]
    obtain ⟨hch, -, -, hsz⟩ := h3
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

/-! ## The list run against `place` -/

theorem lstep_sub {E : Env} {L L' : List Nat} {i : Nat} (h : lstep E L i = some L') (hnd : L.Nodup) :
    L.Sublist L' ∧ L'.Nodup := by
  unfold lstep at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · rename_i hc
        split at h
        · cases h
        · cases h
          exact ⟨SwapProof.sublist_insertAt,
            SwapProof.nodup_insertAt (fun h' => hc (List.contains_iff_mem.2 h')) hnd⟩
    · split at h
      · cases h; exact ⟨List.Sublist.refl _, hnd⟩
      · cases h

theorem fold_sub {E : Env} : ∀ {l : List Nat} {L L' : List Nat}, l.foldlM (lstep E) L = some L' →
    L.Nodup → L.Sublist L' ∧ L'.Nodup
  | [], L, L', h, hnd => by cases h; exact ⟨List.Sublist.refl _, hnd⟩
  | i :: l, L, L', h, hnd => by
    simp only [List.foldlM_cons] at h
    cases h1 : lstep E L i with
    | none => rw [h1] at h; cases h
    | some L1 =>
      rw [h1] at h
      obtain ⟨a, b⟩ := lstep_sub h1 hnd
      obtain ⟨c, d⟩ := fold_sub h b
      exact ⟨a.trans c, d⟩

theorem idxOf?_atoms {y : Nat} : ∀ {L : List Nat},
    (L.map Anchor.atom ++ [Anchor.stop]).idxOf? (.atom y) = if y ∈ L then some (L.idxOf y) else none
  | [] => by simp [List.idxOf?_cons]
  | x :: L => by
    rw [List.map_cons, List.cons_append, List.idxOf?_cons, idxOf?_atoms]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : (Anchor.atom x == Anchor.atom y) = false := by simp [hxy]
      rw [this]
      by_cases hy : y ∈ L
      · simp [hy, List.idxOf_cons, hxy]
      · have : y ∉ x :: L := by simp [hy, Ne.symm hxy]
        simp [hy, this]

theorem idxOf?_stop : ∀ {L : List Nat}, (L.map Anchor.atom ++ [Anchor.stop]).idxOf? .stop = some L.length
  | [] => by simp [List.idxOf?_cons]
  | x :: L => by
    rw [List.map_cons, List.cons_append, List.idxOf?_cons, idxOf?_stop]
    simp

/-- Index of an anchor in the full state (`none` when missing). -/
def fidx (L : List Nat) : Anchor → Option Nat
  | .start => some 0
  | .stop => some (L.length + 1)
  | .atom y => if y ∈ L then some (L.idxOf y + 1) else none

theorem full_idxOf? (s : State) (a : Anchor) : s.full.idxOf? a = fidx s.ids a := by
  unfold State.full
  cases a with
  | start => simp [List.idxOf?_cons, fidx]
  | stop =>
    rw [List.cons_append, List.idxOf?_cons, show (Anchor.start == Anchor.stop) = false from rfl,
      idxOf?_stop]
    simp [fidx]
  | atom y =>
    rw [List.cons_append, List.idxOf?_cons, show (Anchor.start == Anchor.atom y) = false from rfl,
      idxOf?_atoms]
    simp only [Bool.false_eq_true, ite_false, fidx]
    split <;> simp

theorem place_ins_eq {p : Op} {u v : Anchor} (hr : p.raw = .ins u v) (s : State) :
    place p s = if s.ids.contains p.id then none else
      if okU s.ids u && okV s.ids v && decide (posA s.ids u < posA s.ids v)
      then some (insertAt (p.id, true) (posA s.ids u) s) else none := by
  unfold place
  rw [hr]
  simp only [full_idxOf?]
  split
  · rfl
  · cases u <;> cases v <;> simp only [fidx, okU, okV, posA] <;>
      (try split) <;> (try split) <;> simp_all
    all_goals (try (rename_i x; intro h1 h2; exact (x _ _ h1 rfl h2 rfl).elim))
    all_goals (obtain ⟨hm, _⟩ := ‹_ ∈ s.ids ∧ _›; have := List.idxOf_lt_length_of_mem hm; omega)

theorem ids_del (s : State) (x : Nat) : State.ids (s.map fun p => (p.1, p.2 && p.1 != x)) = s.ids := by
  simp [State.ids, List.map_map, Function.comp_def]

/-- An op of the environment and its expansion agree on id and raw. -/
def Agree (E : Env) (p : Op) (c : Nat) : Prop := ∃ o, E.ops[c]? = some o ∧ o.id = c ∧ p.id = c ∧ p.raw = o.raw

theorem place_ok {E : Env} {p : Op} {c : Nat} (hp : Agree E p c) {s s' : State}
    (h : place p s = some s') : lstep E s.ids c = some s'.ids := by
  obtain ⟨o, ho, hoid, hpid, hpr⟩ := hp
  unfold lstep
  rw [ho]
  simp only
  cases hr : o.raw with
  | del x =>
    rw [hr] at hpr
    unfold place at h
    rw [hpr] at h
    simp only at h
    split at h
    · cases h; rw [ids_del]; simp_all
    · cases h
  | ins u v =>
    rw [hr] at hpr
    rw [place_ins_eq hpr] at h
    simp only
    rw [hoid, ← hpid]
    split at h
    · cases h
    · rename_i hc
      rw [if_neg hc]
      split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rw [if_neg (by simp [hok.1.1, hok.1.2]), SwapProof.ids_insertAt]
      · cases h

/-- Where `place` fails but `lstep` does not, the insert has atom contexts
in the wrong order. -/
theorem place_bad {E : Env} {p : Op} {c : Nat} (hp : Agree E p c) {s : State} {L' : List Nat}
    (h : place p s = none) (hl : lstep E s.ids c = some L') :
    ∃ o y z, E.ops[c]? = some o ∧ o.raw = .ins (.atom y) (.atom z) ∧ y ∈ s.ids ∧ z ∈ s.ids ∧
      s.ids.idxOf z ≤ s.ids.idxOf y ∧ L' = insertAt c (s.ids.idxOf y + 1) s.ids := by
  obtain ⟨o, ho, hoid, hpid, hpr⟩ := hp
  unfold lstep at hl
  rw [ho] at hl
  simp only at hl
  cases hr : o.raw with
  | del x =>
    rw [hr] at hpr hl
    unfold place at h
    rw [hpr] at h
    simp only at h hl
    split at hl
    · rename_i hx; rw [if_pos hx] at h; cases h
    · cases hl
  | ins u v =>
    rw [hr] at hpr hl
    rw [place_ins_eq hpr, hpid] at h
    simp only at hl
    rw [hoid] at hl
    by_cases hc : s.ids.contains c = true
    · rw [if_pos hc] at hl; cases hl
    rw [if_neg hc] at hl h
    by_cases hok : (okU s.ids u && okV s.ids v) = true
    · rw [if_neg (by simp [hok])] at hl
      cases hl
      have hlt : ¬ posA s.ids u < posA s.ids v := by
        intro hlt; rw [if_pos (by simp [hok, hlt])] at h; cases h
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hu, hv⟩ := hok
      cases u with
      | stop => cases hu
      | start =>
        cases v with
        | start => cases hv
        | stop => exact absurd (by simp [posA]) hlt
        | atom z => exact absurd (by simp [posA]) hlt
      | atom y =>
        cases v with
        | start => cases hv
        | stop =>
          have := List.idxOf_lt_length_of_mem (List.contains_iff_mem.1 hu)
          exact absurd (by simp only [posA]; omega) hlt
        | atom z =>
          refine ⟨o, y, z, ho, hr, List.contains_iff_mem.1 hu, List.contains_iff_mem.1 hv, ?_, rfl⟩
          simp only [posA] at hlt; omega
    · rw [if_pos (by simp [hok])] at hl; cases hl

/-! ## Whole runs -/

theorem run_ok {E : Env} {xop : Nat → Op} : ∀ {l : List Nat} {s s' : State},
    (∀ c ∈ l, Agree E (xop c) c) → placeRun (l.map xop) s = some s' →
    l.foldlM (lstep E) s.ids = some s'.ids
  | [], s, s', _, h => by cases h; rfl
  | c :: l, s, s', hx, h => by
    rw [List.map_cons, placeRun_cons] at h
    simp only [List.foldlM_cons]
    cases hp : place (xop c) s with
    | none => rw [hp] at h; cases h
    | some s1 =>
      rw [hp] at h
      rw [place_ok (hx c (List.mem_cons_self ..)) hp]
      exact run_ok (fun c' hc' => hx c' (List.mem_cons_of_mem _ hc')) h

theorem pair_sub_insertAt {c y z : Nat} {L : List Nat} (hnd : L.Nodup) (hy : y ∈ L) (hz : z ∈ L)
    (hle : L.idxOf z ≤ L.idxOf y) : [z, c].Sublist (insertAt c (L.idxOf y + 1) L) := by
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hy
  have hy1 : y ∉ L1 := fun h' => (List.nodup_append.1 hnd).2.2 _ h' _ (List.mem_cons_self ..) rfl
  rw [idxOf_mid hy1, insertAt_succ_mid]
  have hz' : z ∈ L1 ++ [y] := by
    apply (mem_of_idx (V := L2)).2
    have e : L1 ++ [y] ++ L2 = L1 ++ y :: L2 := by simp
    rw [e]; rw [idxOf_mid hy1] at hle; simp; omega
  have e : L1 ++ y :: c :: L2 = (L1 ++ [y]) ++ c :: L2 := by simp
  rw [e]
  exact (List.singleton_sublist.2 hz').append (List.singleton_sublist.2 (List.mem_cons_self ..))

/-- Where `placeRun` fails and the list run succeeds, some insert's down-context
ends up before it. -/
theorem run_fail {E : Env} {xop : Nat → Op} : ∀ {l : List Nat} {s : State} {Lf : List Nat},
    (∀ c ∈ l, Agree E (xop c) c) → s.ids.Nodup → placeRun (l.map xop) s = none →
    l.foldlM (lstep E) s.ids = some Lf →
    ∃ c ∈ l, ∃ o y z, E.ops[c]? = some o ∧ o.raw = .ins (.atom y) (.atom z) ∧ [z, c].Sublist Lf
  | [], _, _, _, _, h, _ => by cases h
  | c :: l, s, Lf, hx, hnd, h, hl => by
    rw [List.map_cons, placeRun_cons] at h
    simp only [List.foldlM_cons] at hl
    cases h1 : lstep E s.ids c with
    | none => rw [h1] at hl; cases hl
    | some L1 =>
      rw [h1] at hl
      have hx' : ∀ c' ∈ l, Agree E (xop c') c' := fun c' hc' => hx c' (List.mem_cons_of_mem _ hc')
      cases hp : place (xop c) s with
      | some s1 =>
        rw [hp] at h
        have := place_ok (hx c (List.mem_cons_self ..)) hp
        rw [h1] at this
        cases this
        have hnd1 := (lstep_sub h1 hnd).2
        obtain ⟨c', hc', rest⟩ := run_fail hx' hnd1 h hl
        exact ⟨c', List.mem_cons_of_mem _ hc', rest⟩
      | none =>
        obtain ⟨o, y, z, ho, hr, hy, hz, hle, rfl⟩ := place_bad (hx c (List.mem_cons_self ..)) hp h1
        have hsub := fold_sub hl (lstep_sub h1 hnd).2
        exact ⟨c, List.mem_cons_self .., o, y, z, ho, hr,
          (pair_sub_insertAt hnd hy hz hle).trans hsub.1⟩

end Mochi.Impl.Fast.LP
