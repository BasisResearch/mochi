import Mochi.Search.Proof.Closure

/-!
# The declaration index

* `mem_groupByLast`: `byLast` files each declaration under its last name
  component, and nothing else;
* `mem_candidatesIn`: the candidates of a token are the declarations with
  its last component that pass the filter. A name that `Resolves` or
  `RefersTo` from a token has the token's last component
  (`lastComp_of_resolves`, `lastComp_of_refersTo`), so filtering only the
  candidates loses nothing;
* `mem_usesIn`, `mem_reverseAdj`: the adjacency arrays are `Uses` and its
  converse.
-/

namespace Mochi.Search

open Index

variable {ds : Array Decl}

theorem mem_groupByLast_foldl (ds : Array Decl) (k : String) (j : Nat) :
    ∀ (L : List Nat) (m : Std.HashMap String (List Nat)),
      j ∈ (L.foldl (groupStep ds) m).getD k [] ↔
      j ∈ m.getD k [] ∨ (j ∈ L ∧ ∃ e, ds[j]? = some e ∧ lastComp e.name = k)
  | [], m => by simp
  | i :: L, m => by
    rw [List.foldl_cons, mem_groupByLast_foldl ds k j L, groupStep]
    cases hi : ds[i]? with
    | none =>
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h1, h2⟩
      · rintro (h | ⟨rfl | h1, e, he, hk⟩)
        · exact Or.inl h
        · rw [hi] at he; cases he
        · exact Or.inr ⟨h1, e, he, hk⟩
    | some d =>
      simp only [Std.HashMap.getD_insert, List.mem_cons]
      by_cases hk : lastComp d.name = k
      · subst hk
        simp only [beq_self_eq_true, if_true, List.mem_cons]
        constructor
        · rintro ((rfl | h) | ⟨h1, h2⟩)
          · exact Or.inr ⟨Or.inl rfl, d, hi, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h1, h2⟩
        · rintro (h | ⟨rfl | h1, h2⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨h1, h2⟩
      · have : ¬ ((lastComp d.name == k) = true) := by simpa using hk
        simp only [this, if_false]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h1, h2⟩
        · rintro (h | ⟨rfl | h1, e, he, hk'⟩)
          · exact Or.inl h
          · rw [hi] at he; cases he; exact absurd hk' hk
          · exact Or.inr ⟨h1, e, he, hk'⟩

theorem mem_groupByLast (ds : Array Decl) (k : String) (j : Nat) :
    j ∈ (groupByLast ds).getD k [] ↔ ∃ e, ds[j]? = some e ∧ lastComp e.name = k := by
  unfold groupByLast
  rw [mem_groupByLast_foldl]
  simp only [Std.HashMap.getD_empty, List.not_mem_nil, false_or, List.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨e, he, hk⟩
    exact ⟨(Array.getElem?_eq_some_iff.1 he).1, e, he, hk⟩

theorem mem_candidatesIn (ds : Array Decl) (t : Name) (P : Name → Bool) (j : Nat) :
    j ∈ candidatesIn ds (groupByLast ds) t P ↔
      ∃ e, ds[j]? = some e ∧ lastComp e.name = lastComp t ∧ P e.name = true := by
  unfold candidatesIn
  rw [List.mem_filter, mem_groupByLast]
  constructor
  · rintro ⟨⟨e, he, hk⟩, hp⟩
    rw [he] at hp
    exact ⟨e, he, hk, hp⟩
  · rintro ⟨e, he, hk, hp⟩
    exact ⟨⟨e, he, hk⟩, by rw [he]; exact hp⟩

theorem lastComp_append {p t : Name} (ht : t ≠ []) : lastComp (p ++ t) = lastComp t := by
  unfold lastComp
  rw [List.getLast?_append]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.getLast?_isSome.2 ht)
  simp [hx]

theorem lastComp_of_resolves {d : Decl} {t n : Name} (h : Resolves d t n) : lastComp n = lastComp t := by
  obtain ⟨ht, p, _, rfl⟩ := h
  exact lastComp_append ht

theorem lastComp_of_refersTo {t n : Name} (h : RefersTo t n) : lastComp n = lastComp t := by
  obtain ⟨ht, p, rfl⟩ := h
  exact lastComp_append ht

theorem mem_usesIn (ds : Array Decl) (i j : Nat) :
    j ∈ usesIn ds (groupByLast ds) i ↔
      i ≠ j ∧ ∃ d e, ds[i]? = some d ∧ ds[j]? = some e ∧ ∃ t ∈ d.toks, Resolves d t e.name := by
  unfold usesIn
  cases hi : ds[i]? with
  | none => simp
  | some d =>
    simp only [List.mem_eraseDups, List.mem_filter, List.mem_flatMap, mem_candidatesIn, bne_iff_ne,
      ne_eq, Option.some.injEq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨t, ht, e, he, _, hr⟩, hne⟩
      exact ⟨fun h => hne h.symm, d, e, rfl, he, t, ht, hr⟩
    · rintro ⟨hne, d', e, rfl, he, t, ht, hr⟩
      exact ⟨⟨t, ht, e, he, lastComp_of_resolves hr, hr⟩, fun h => hne h.symm⟩

/-! ## The built index -/

variable (src : Source)

theorem build_decls : (Index.build src).decls = src.decls.toArray := rfl

theorem build_decl_get (i : Nat) : (Index.build src).decls[i]? = src.decls[i]? := by
  rw [build_decls, List.getElem?_toArray]

theorem uses_eq (i : Nat) :
    (Index.build src).uses i = usesIn src.decls.toArray (groupByLast src.decls.toArray) i := by
  unfold Index.uses Index.build
  simp only [Array.getElem?_ofFn]
  split
  · rfl
  · rename_i h
    unfold usesIn
    have : src.decls.toArray[i]? = none := by simp only [List.getElem?_toArray]; simp_all
    simp [this]

theorem uses_iff (i j : Nat) : j ∈ (Index.build src).uses i ↔ Uses src i j := by
  rw [uses_eq, mem_usesIn]
  simp only [List.getElem?_toArray]
  rfl

theorem fwd_size : (Index.build src).fwd.size = src.decls.length := by
  simp [Index.build]

theorem uses_lt {i j : Nat} (h : Uses src i j) : j < src.decls.length := by
  obtain ⟨_, _, e, _, he, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 he).1

theorem uses_lt_left {i j : Nat} (h : Uses src i j) : i < src.decls.length := by
  obtain ⟨_, d, _, hd, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hd).1

theorem edge_fwd (i j : Nat) : Edge (Index.build src).fwd i j ↔ Uses src i j := by
  unfold Edge
  rw [fwd_size]
  have := uses_iff src i j
  unfold Index.uses at this
  rw [this]
  exact ⟨fun h => h.1, fun h => ⟨h, uses_lt src h⟩⟩

/-! ## The reversed adjacency -/

def getL (a : Array (List Nat)) (i : Nat) : List Nat := (a[i]?).getD []

theorem mem_inner (j : Nat) :
    ∀ (l : List Nat) (acc : Array (List Nat)) (x y : Nat),
      (y ∈ getL (l.foldl (fun acc i => acc.modify i (j :: ·)) acc) x ↔
        y ∈ getL acc x ∨ (y = j ∧ x ∈ l ∧ x < acc.size)) ∧
      (l.foldl (fun acc i => acc.modify i (j :: ·)) acc).size = acc.size
  | [], acc, x, y => by simp
  | i :: l, acc, x, y => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := mem_inner j l (acc.modify i (j :: ·)) x y
    refine ⟨?_, by rw [h2, Array.size_modify]⟩
    rw [h1, Array.size_modify]
    unfold getL
    rw [Array.getElem?_modify]
    by_cases hix : i = x
    · subst hix
      cases hx : acc[i]? with
      | none =>
        have : ¬ i < acc.size := fun h => by simp [Array.getElem?_eq_getElem h] at hx
        simp [this]
      | some v =>
        have : i < acc.size := (Array.getElem?_eq_some_iff.1 hx).1
        simp only [ite_true, Option.map_some, Option.getD_some, List.mem_cons, this, and_true, true_or]
        constructor
        · rintro ((h | h) | ⟨h, _⟩)
          · exact Or.inr h
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
    · rw [if_neg hix]
      simp only [List.mem_cons, Ne.symm hix, false_or]

theorem mem_outer (fwd : Array (List Nat)) :
    ∀ (L : List Nat) (acc : Array (List Nat)) (x y : Nat),
      (y ∈ getL (L.foldl (fun acc j => ((fwd[j]?).getD []).foldl (fun acc i => acc.modify i (j :: ·)) acc) acc) x ↔
        y ∈ getL acc x ∨ (y ∈ L ∧ x ∈ getL fwd y ∧ x < acc.size)) ∧
      (L.foldl (fun acc j => ((fwd[j]?).getD []).foldl (fun acc i => acc.modify i (j :: ·)) acc) acc).size =
        acc.size
  | [], acc, x, y => by simp
  | j :: L, acc, x, y => by
    rw [List.foldl_cons]
    obtain ⟨i1, i2⟩ := mem_inner j ((fwd[j]?).getD []) acc x y
    obtain ⟨h1, h2⟩ := mem_outer fwd L (((fwd[j]?).getD []).foldl (fun acc i => acc.modify i (j :: ·)) acc) x y
    refine ⟨?_, by rw [h2, i2]⟩
    rw [h1, i1, i2]
    unfold getL
    simp only [List.mem_cons]
    constructor
    · rintro ((h | ⟨rfl, h, hx⟩) | ⟨h, h', hx⟩)
      · exact Or.inl h
      · exact Or.inr ⟨Or.inl rfl, h, hx⟩
      · exact Or.inr ⟨Or.inr h, h', hx⟩
    · rintro (h | ⟨rfl | h, h', hx⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨rfl, h', hx⟩)
      · exact Or.inr ⟨h, h', hx⟩

theorem mem_reverseAdj (fwd : Array (List Nat)) (x y : Nat) :
    y ∈ getL (reverseAdj fwd) x ↔ y < fwd.size ∧ x ∈ getL fwd y ∧ x < fwd.size := by
  unfold reverseAdj
  rw [(mem_outer fwd _ _ x y).1]
  unfold getL
  simp only [Array.getElem?_replicate, Array.size_replicate, List.mem_range]
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · split at h <;> simp at h
    · exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact Or.inr ⟨h1, h2, h3⟩

theorem size_reverseAdj (fwd : Array (List Nat)) : (reverseAdj fwd).size = fwd.size := by
  unfold reverseAdj
  rw [(mem_outer fwd _ _ 0 0).2]
  simp

theorem usedBy_iff (i j : Nat) : i ∈ (Index.build src).usedBy j ↔ Uses src i j := by
  have h := mem_reverseAdj (Index.build src).fwd j i
  unfold getL at h
  unfold Index.usedBy
  rw [show (Index.build src).bwd = reverseAdj (Index.build src).fwd from rfl, h, fwd_size]
  have := uses_iff src i j
  unfold Index.uses at this
  rw [this]
  exact ⟨fun h => h.2.1, fun h => ⟨uses_lt_left src h, h, uses_lt src h⟩⟩

theorem edge_bwd (i j : Nat) : Edge (Index.build src).bwd j i ↔ Uses src i j := by
  unfold Edge
  rw [show (Index.build src).bwd = reverseAdj (Index.build src).fwd from rfl, size_reverseAdj, fwd_size]
  have := usedBy_iff src i j
  unfold Index.usedBy at this
  rw [show (Index.build src).bwd = reverseAdj (Index.build src).fwd from rfl] at this
  rw [this]
  exact ⟨fun h => h.1, fun h => ⟨h, uses_lt_left src h⟩⟩

theorem transGen_congr {α} {r s : α → α → Prop} (h : ∀ a b, r a b ↔ s a b) {a b : α} :
    Relation.TransGen r a b ↔ Relation.TransGen s a b := by
  have : r = s := funext fun a => funext fun b => propext (h a b)
  rw [this]

theorem transGen_swap {α} {r : α → α → Prop} {a b : α} :
    Relation.TransGen (fun x y => r y x) a b ↔ Relation.TransGen r b a := by
  constructor
  · intro h
    induction h with
    | single h => exact .single h
    | tail _ h ih => exact Relation.TransGen.trans (.single h) ih
  · intro h
    induction h with
    | single h => exact .single h
    | tail _ h ih => exact Relation.TransGen.trans (.single h) ih

theorem deps_iff (i j : Nat) : j ∈ (Index.build src).deps i ↔ DependsOn src i j := by
  unfold Index.deps DependsOn
  rw [mem_reach]
  exact transGen_congr (edge_fwd src)

theorem dependents_iff (i j : Nat) : i ∈ (Index.build src).dependents j ↔ DependsOn src i j := by
  unfold Index.dependents DependsOn
  rw [mem_reach, transGen_congr (r := Edge (Index.build src).bwd) (s := fun x y => Uses src y x)
    (fun a b => edge_bwd src b a), transGen_swap]

theorem hasSorry_iff (i : Nat) :
    (Index.build src).hasSorry i = true ↔ ∃ d, src.decls[i]? = some d ∧ HasSorry d := by
  unfold Index.hasSorry
  rw [build_decl_get]
  cases src.decls[i]? with
  | none => simp
  | some d => simp [HasSorry]

end Mochi.Search
