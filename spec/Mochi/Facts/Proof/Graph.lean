import Mochi.Facts.Graph
import Mochi.Search.Proof.Decls

/-!
# The fact graph is the relations it claims to be

`mem_uses`, `mem_deps`, `mem_axiomsOf` and `hasSorry_iff`: each query of
`Facts/Graph.lean` is exactly its specification (`Uses`, its transitive
closure, and `IsAx`). The dependency walk is C9's proved worklist closure
(`Search.mem_reach`), so the work here is the translation between
declaration numbers and names, which needs names to be unique — true of an
environment, and the hypothesis `Keyed` below.
-/

namespace Mochi.Facts

open Mochi.Impl Mochi.Search

variable {G : Raw}

/-- A report keys its declarations: no name occurs twice. True of an
environment's constant table. -/
def Keyed (G : Raw) : Prop := (G.map (·.name)).Nodup

/-! ## Reading the arrays -/

theorem of_decls : (Graph.of G).decls = G.toArray := rfl

theorem at?_eq (i : Nat) : (Graph.of G).at? i = G[i]? := by
  simp [Graph.at?, Graph.of]

theorem at?_mem {i : Nat} {d : RawDecl} (h : (Graph.of G).at? i = some d) : d ∈ G := by
  rw [at?_eq] at h; exact List.mem_of_getElem? h

theorem exists_at? {d : RawDecl} (h : d ∈ G) : ∃ i, (Graph.of G).at? i = some d := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  exact ⟨i, by rw [at?_eq, List.getElem?_eq_getElem hi, he]⟩

theorem adj_size : (Graph.of G).adj.size = G.length := by simp [Graph.of]

theorem at?_lt {i : Nat} {d : RawDecl} (h : (Graph.of G).at? i = some d) :
    i < (Graph.of G).adj.size := by
  rw [at?_eq] at h
  rw [adj_size]
  exact (List.getElem?_eq_some_iff.1 h).1

theorem num?_at {n : String} {i : Nat} (h : (Graph.of G).num? n = some i) :
    ∃ d, (Graph.of G).at? i = some d ∧ d.name = n := by
  have hm : i ∈ ((Graph.of G).names.getD n []) := by
    unfold Graph.num? at h
    exact List.mem_of_mem_head? h
  obtain ⟨e, he, hn⟩ := (mem_byName G.toArray n i).1 hm
  exact ⟨e, he, hn⟩

theorem num?_none {n : String} (h : (Graph.of G).num? n = none) (d : RawDecl) (hd : d ∈ G) :
    d.name ≠ n := by
  intro hn
  obtain ⟨i, hi⟩ := exists_at? hd
  have : i ∈ ((Graph.of G).names.getD n []) := (mem_byName G.toArray n i).2 ⟨d, hi, hn⟩
  unfold Graph.num? at h
  rw [List.head?_eq_none_iff] at h
  rw [h] at this
  exact absurd this (List.not_mem_nil)

/-- With unique names, the number of a name is the only one. -/
theorem num?_unique (hk : Keyed G) {n : String} {i j : Nat} {d e : RawDecl}
    (hi : (Graph.of G).at? i = some d) (hj : (Graph.of G).at? j = some e)
    (hdn : d.name = n) (hen : e.name = n) : i = j := by
  rw [at?_eq] at hi hj
  obtain ⟨hil, hie⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hjl, hje⟩ := List.getElem?_eq_some_iff.1 hj
  have hil' : i < (G.map (·.name)).length := by simpa using hil
  have heq : (G.map (·.name))[i]'hil' = (G.map (·.name))[j]'(by simpa using hjl) := by
    simp only [List.getElem_map, hie, hje, hdn, hen]
  exact (List.Nodup.getElem_inj hk).1 heq

/-- With unique names, a declaration of the report is the one its name finds. -/
theorem find?_eq (hk : Keyed G) {d : RawDecl} (hd : d ∈ G) :
    (Graph.of G).find? d.name = some d := by
  obtain ⟨i, hi⟩ := exists_at? hd
  have hm : i ∈ ((Graph.of G).names.getD d.name []) :=
    (mem_byName G.toArray d.name i).2 ⟨d, hi, rfl⟩
  unfold Graph.find? Graph.num?
  cases hh : ((Graph.of G).names.getD d.name []).head? with
  | none =>
    rw [List.head?_eq_none_iff] at hh
    rw [hh] at hm; exact absurd hm (List.not_mem_nil)
  | some j =>
    obtain ⟨e, he, hen⟩ := num?_at (n := d.name) (by unfold Graph.num?; exact hh)
    have hji : j = i := num?_unique hk he hi hen rfl
    subst hji
    simpa using hi

/-! ## Edges are `Uses` -/

theorem adj_size' : (Graph.of G).adj.size = G.length := by simp [Graph.of]

theorem adj_get (i : Nat) :
    (Graph.of G).adj[i]? =
      ((Graph.of G).at? i).map fun d => d.refs.flatMap fun r => (Graph.of G).names.getD r [] := by
  show ((G.map fun d => d.refs.flatMap fun r => (byName G.toArray).getD r []).toArray)[i]? = _
  rw [List.getElem?_toArray, List.getElem?_map, at?_eq]
  rfl

theorem edge_iff {i j : Nat} : Edge (Graph.of G).adj i j ↔
    ∃ d e, (Graph.of G).at? i = some d ∧ (Graph.of G).at? j = some e ∧ e.name ∈ d.refs := by
  constructor
  · rintro ⟨hmem, hlt⟩
    cases hi : (Graph.of G).at? i with
    | none =>
      have hnone : (Graph.of G).adj[i]? = none := by
        rw [adj_get i, hi]; rfl
      rw [hnone] at hmem
      exact absurd hmem (List.not_mem_nil)
    | some d =>
      rw [adj_get i, hi] at hmem
      simp only [Option.map_some, Option.getD_some, List.mem_flatMap] at hmem
      obtain ⟨r, hr, hj⟩ := hmem
      obtain ⟨e, he, hen⟩ := (mem_byName G.toArray r j).1 hj
      exact ⟨d, e, rfl, he, hen ▸ hr⟩
  · rintro ⟨d, e, hi, hj, hr⟩
    refine ⟨?_, ?_⟩
    · rw [adj_get i, hi]
      simp only [Option.map_some, Option.getD_some, List.mem_flatMap]
      exact ⟨e.name, hr, (mem_byName G.toArray e.name j).2 ⟨e, hj, rfl⟩⟩
    · exact at?_lt hj

theorem edge_at_left {i j : Nat} (h : Edge (Graph.of G).adj i j) :
    ∃ d, (Graph.of G).at? i = some d :=
  let ⟨d, _, hi, _, _⟩ := edge_iff.1 h; ⟨d, hi⟩

theorem uses_edge (hk : Keyed G) {i j : Nat} {d e : RawDecl}
    (hi : (Graph.of G).at? i = some d) (hj : (Graph.of G).at? j = some e) :
    Edge (Graph.of G).adj i j ↔ Uses G d.name e.name := by
  constructor
  · intro h
    obtain ⟨d', e', hi', hj', hr⟩ := edge_iff.1 h
    have hdd : d' = d := Option.some.inj (hi'.symm.trans hi)
    have hee : e' = e := Option.some.inj (hj'.symm.trans hj)
    rw [hdd, hee] at hr
    exact ⟨⟨d, at?_mem hi, rfl, hr⟩, ⟨e, at?_mem hj, rfl⟩⟩
  · rintro ⟨⟨d₀, hd₀, hn₀, hr₀⟩, -⟩
    obtain ⟨i₀, hi₀⟩ := exists_at? hd₀
    have hii : i₀ = i := num?_unique hk hi₀ hi hn₀ rfl
    rw [hii] at hi₀
    have hdd : d₀ = d := Option.some.inj (hi₀.symm.trans hi)
    exact edge_iff.2 ⟨d, e, hi, hj, hdd ▸ hr₀⟩

/-- A chain of `Uses` starts at a declaration of the report. -/
theorem uses_left {a b : String} (h : Relation.TransGen (Uses G) a b) :
    ∃ d ∈ G, d.name = a := by
  induction h with
  | single hu => exact hu.1.imp fun d hd => ⟨hd.1, hd.2.1⟩
  | tail _ _ ih => exact ih

/-- A chain of `Uses` ends at a declaration of the report. -/
theorem uses_right {a b : String} (h : Relation.TransGen (Uses G) a b) :
    ∃ d ∈ G, d.name = b := by
  induction h with
  | single hu => exact hu.2
  | tail _ hkb _ => exact hkb.2

theorem edge_to_uses (hk : Keyed G) {i j : Nat} {d : RawDecl}
    (hi : (Graph.of G).at? i = some d) (h : Relation.TransGen (Edge (Graph.of G).adj) i j) :
    ∃ e, (Graph.of G).at? j = some e ∧ Relation.TransGen (Uses G) d.name e.name := by
  induction h with
  | @single j hij =>
    obtain ⟨d', e, hi', hj, hr⟩ := edge_iff.1 hij
    exact ⟨e, hj, .single ((uses_edge hk hi hj).1 hij)⟩
  | @tail k j hik hkj ih =>
    obtain ⟨c, hc, hdc⟩ := ih
    obtain ⟨c', e, hk', hj, hr⟩ := edge_iff.1 hkj
    exact ⟨e, hj, hdc.tail ((uses_edge hk hc hj).1 hkj)⟩

theorem uses_to_edge (hk : Keyed G) {i : Nat} {d : RawDecl} {m : String}
    (hi : (Graph.of G).at? i = some d) (h : Relation.TransGen (Uses G) d.name m) :
    ∃ j e, (Graph.of G).at? j = some e ∧ e.name = m ∧
      Relation.TransGen (Edge (Graph.of G).adj) i j := by
  induction h with
  | @single m hu =>
    obtain ⟨e₀, he₀, hen₀⟩ := hu.2
    obtain ⟨j, hj⟩ := exists_at? he₀
    exact ⟨j, e₀, hj, hen₀, .single ((uses_edge hk hi hj).2 (hen₀ ▸ hu))⟩
  | @tail k m hdk hkm ih =>
    obtain ⟨j, e, hj, hen, hij⟩ := ih
    obtain ⟨e₀, he₀, hen₀⟩ := hkm.2
    obtain ⟨j', hj'⟩ := exists_at? he₀
    refine ⟨j', e₀, hj', hen₀, hij.tail ((uses_edge hk hj hj').2 ?_)⟩
    rw [hen, hen₀]
    exact hkm

/-! ## The queries -/

theorem find?_at {n : String} {d : RawDecl} (h : (Graph.of G).find? n = some d) :
    ∃ i, (Graph.of G).at? i = some d ∧ d.name = n := by
  unfold Graph.find? at h
  cases hn : (Graph.of G).num? n with
  | none => rw [hn] at h; exact absurd h (by simp)
  | some i =>
    rw [hn] at h
    obtain ⟨d', hd', hn'⟩ := num?_at hn
    simp only [Option.bind_some] at h
    have : d' = d := Option.some.inj (hd'.symm.trans h)
    exact ⟨i, this ▸ hd', this ▸ hn'⟩

theorem mem_uses (hk : Keyed G) {n m : String} :
    m ∈ (Graph.of G).uses n ↔ Uses G n m := by
  unfold Graph.uses
  cases hf : (Graph.of G).find? n with
  | none =>
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨⟨d₀, hd₀, hn₀, -⟩, -⟩
    rw [← hn₀, find?_eq hk hd₀] at hf
    exact absurd hf (by simp)
  | some d =>
    obtain ⟨i, hi, hin⟩ := find?_at hf
    simp only [List.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
    constructor
    · rintro ⟨hm, hne⟩
      obtain ⟨j, hj⟩ := hne
      obtain ⟨e, he, hen⟩ := (mem_byName G.toArray m j).1 hj
      exact ⟨⟨d, at?_mem hi, hin, hm⟩, ⟨e, at?_mem he, hen⟩⟩
    · rintro ⟨⟨d₀, hd₀, hn₀, hr₀⟩, ⟨e₀, he₀, hen₀⟩⟩
      obtain ⟨i₀, hi₀⟩ := exists_at? hd₀
      have hii : i₀ = i := num?_unique hk hi₀ hi hn₀ hin
      rw [hii] at hi₀
      have hdd : d₀ = d := Option.some.inj (hi₀.symm.trans hi)
      obtain ⟨j, hj⟩ := exists_at? he₀
      exact ⟨hdd ▸ hr₀, ⟨j, (mem_byName G.toArray m j).2 ⟨e₀, hj, hen₀⟩⟩⟩

theorem mem_deps (hk : Keyed G) {n m : String} :
    m ∈ (Graph.of G).deps n ↔ Relation.TransGen (Uses G) n m := by
  unfold Graph.deps
  cases hn : (Graph.of G).num? n with
  | none =>
    simp only [List.not_mem_nil, false_iff]
    intro h
    obtain ⟨d, hd, hdn⟩ := uses_left h
    exact num?_none hn d hd hdn
  | some i =>
    obtain ⟨d, hd, hdn⟩ := num?_at hn
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨j, hj, hm⟩
      obtain ⟨e, he, hdu⟩ := edge_to_uses hk hd ((mem_reach _ _ _).1 hj)
      rw [he] at hm
      simp only [Option.map_some, Option.some.injEq] at hm
      rw [← hdn, ← hm]
      exact hdu
    · intro h
      rw [← hdn] at h
      obtain ⟨j, e, hj, hen, hij⟩ := uses_to_edge hk hd h
      exact ⟨j, (mem_reach _ _ _).2 hij, by rw [hj]; simp [hen]⟩

/-! ## Axioms, as `CollectAxioms` collects them -/

theorem edge_lt_left {adj : Array (List Nat)} {i j : Nat} (h : Edge adj i j) : i < adj.size := by
  rcases Nat.lt_or_ge i adj.size with hlt | hge
  · exact hlt
  · have hn : adj[i]? = none := Array.getElem?_eq_none hge
    have hm := h.1
    rw [hn] at hm
    exact absurd hm (List.not_mem_nil)

theorem mem_modify (x a : String) (acc : Array (List String)) (j i : Nat) :
    a ∈ (((acc.modify j (x :: ·))[i]?).getD []) ↔
      (a ∈ ((acc[i]?).getD []) ∨ (a = x ∧ i = j ∧ i < acc.size)) := by
  rw [Array.getElem?_modify]
  by_cases hij : j = i
  · subst hij
    cases hv : acc[j]? with
    | none =>
      have hlt : ¬ j < acc.size := by
        intro h; rw [Array.getElem?_eq_getElem h] at hv; simp at hv
      simp [hlt]
    | some v =>
      have hlt : j < acc.size := (Array.getElem?_eq_some_iff.1 hv).1
      simp only [Option.map_some, Option.getD_some, hlt, and_true]
      grind
  · simp only [if_neg hij]
    grind

theorem mem_mark (x a : String) : ∀ (L : List Nat) (acc : Array (List String)) (i : Nat),
    a ∈ (((L.foldl (fun acc j => acc.modify j (x :: ·)) acc)[i]?).getD []) ↔
      (a ∈ ((acc[i]?).getD []) ∨ (a = x ∧ i ∈ L ∧ i < acc.size))
  | [], acc, i => by simp
  | j :: L, acc, i => by
    rw [List.foldl_cons, mem_mark x a L, mem_modify]
    simp only [Array.size_modify, List.mem_cons]
    grind

theorem size_mark (x : String) : ∀ (L : List Nat) (acc : Array (List String)),
    (L.foldl (fun acc j => acc.modify j (x :: ·)) acc).size = acc.size
  | [], _ => rfl
  | j :: L, acc => by rw [List.foldl_cons, size_mark x L]; simp

theorem size_axStep (bwd : Array (List Nat)) (acc : Array (List String)) (ia : Nat × String) :
    (Graph.axStep bwd acc ia).size = acc.size := by
  unfold Graph.axStep
  rw [size_mark]
  simp

theorem mem_axStep (bwd : Array (List Nat)) (acc : Array (List String)) (ia : Nat × String)
    (i : Nat) (a : String) :
    a ∈ (((Graph.axStep bwd acc ia)[i]?).getD []) ↔
      (a ∈ ((acc[i]?).getD []) ∨
        (a = ia.2 ∧ (i = ia.1 ∨ i ∈ reach bwd ia.1) ∧ i < acc.size)) := by
  unfold Graph.axStep
  rw [mem_mark, mem_modify]
  simp only [Array.size_modify]
  grind

theorem mem_axFold (bwd : Array (List Nat)) (i : Nat) (a : String) :
    ∀ (L : List (Nat × String)) (acc : Array (List String)),
      a ∈ (((L.foldl (Graph.axStep bwd) acc)[i]?).getD []) ↔
        (a ∈ ((acc[i]?).getD []) ∨
          ∃ ia ∈ L, a = ia.2 ∧ (i = ia.1 ∨ i ∈ reach bwd ia.1) ∧ i < acc.size)
  | [], acc => by simp
  | ia :: L, acc => by
    rw [List.foldl_cons, mem_axFold bwd i a L, mem_axStep, size_axStep]
    simp only [List.mem_cons]
    grind

theorem mem_axEntries (ds : Array RawDecl) (k : Nat) (a : String) :
    (k, a) ∈ Graph.axEntries ds ↔ ∃ e, ds[k]? = some e ∧ e.isAx ∧ e.name = a := by
  unfold Graph.axEntries
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, hm⟩
    cases hv : ds[j]? with
    | none => rw [hv] at hm; exact absurd hm (by simp)
    | some e =>
      rw [hv] at hm
      by_cases hax : e.isAx
      · simp only [hax, ite_true, Option.some.injEq, Prod.mk.injEq] at hm
        exact ⟨e, hm.1 ▸ hv, hax, hm.2⟩
      · simp only [hax, Bool.false_eq_true] at hm
        exact absurd hm (by simp)
  · rintro ⟨e, he, hax, rfl⟩
    exact ⟨k, (Array.getElem?_eq_some_iff.1 he).1, by rw [he]; simp [hax]⟩

theorem bwd_edge {i j : Nat} :
    Edge (Graph.of G).bwd i j ↔ Edge (Graph.of G).adj j i := by
  show Edge (reverseAdj (Graph.of G).adj) i j ↔ _
  have h := mem_reverseAdj (Graph.of G).adj i j
  unfold getL at h
  unfold Edge
  rw [size_reverseAdj, h]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, -⟩; exact ⟨h2, h3⟩
  · rintro ⟨h2, h3⟩
    have hj : j < (Graph.of G).adj.size :=
      edge_lt_left (adj := (Graph.of G).adj) (i := j) (j := i) ⟨h2, h3⟩
    exact ⟨⟨hj, h2, h3⟩, hj⟩

theorem transGen_bwd {i j : Nat} :
    Relation.TransGen (Edge (Graph.of G).bwd) i j ↔
      Relation.TransGen (Edge (Graph.of G).adj) j i := by
  constructor
  · intro h
    induction h with
    | single hij => exact .single (bwd_edge.1 hij)
    | tail _ hkj ih => exact (Relation.TransGen.single (bwd_edge.1 hkj)).trans ih
  · intro h
    induction h with
    | single hij => exact .single (bwd_edge.2 hij)
    | tail _ hkj ih => exact (Relation.TransGen.single (bwd_edge.2 hkj)).trans ih

/-! ## The axioms of a declaration -/

theorem size_axFold (bwd : Array (List Nat)) :
    ∀ (L : List (Nat × String)) (acc : Array (List String)),
      (L.foldl (Graph.axStep bwd) acc).size = acc.size
  | [], _ => rfl
  | ia :: L, acc => by rw [List.foldl_cons, size_axFold bwd L, size_axStep]

theorem at?_toArray (i : Nat) : G.toArray[i]? = (Graph.of G).at? i := by
  rw [at?_eq, List.getElem?_toArray]

theorem reach_bwd_iff (hk : Keyed G) {i k : Nat} {d e : RawDecl}
    (hd : (Graph.of G).at? i = some d) (he : (Graph.of G).at? k = some e) :
    i ∈ reach (Graph.of G).bwd k ↔ Relation.TransGen (Uses G) d.name e.name := by
  rw [mem_reach, transGen_bwd]
  constructor
  · intro h
    obtain ⟨e', he', hu⟩ := edge_to_uses hk hd h
    have hee : e' = e := Option.some.inj (he'.symm.trans he)
    exact hee ▸ hu
  · intro h
    obtain ⟨j, e', hj, hen, hij⟩ := uses_to_edge hk hd h
    have hjk : j = k := num?_unique hk hj he hen rfl
    exact hjk ▸ hij

/-- The axioms recorded for declaration number `i` are the axioms it reaches,
plus itself if it is one: `CollectAxioms` as a membership law. -/
theorem mem_axOf (hk : Keyed G) {i : Nat} {d : RawDecl}
    (hd : (Graph.of G).at? i = some d) {a : String} :
    a ∈ (((Graph.of G).axOf[i]?).getD []) ↔
      IsAx G a ∧ (a = d.name ∨ Relation.TransGen (Uses G) d.name a) := by
  have hlt : i < G.toArray.size := by
    have h := at?_lt hd; rw [adj_size] at h; simpa using h
  have hinit : ∀ (j : Nat),
      (((Array.replicate G.toArray.size ([] : List String))[j]?).getD []) = [] := by
    intro j; rw [Array.getElem?_replicate]; split <;> rfl
  show a ∈ ((((Graph.axEntries G.toArray).foldl (Graph.axStep (Graph.of G).bwd)
      (Array.replicate G.toArray.size []))[i]?).getD []) ↔ _
  rw [mem_axFold]
  simp only [hinit, List.not_mem_nil, false_or, Array.size_replicate]
  constructor
  · rintro ⟨⟨k, b⟩, hmem, rfl, hor, -⟩
    obtain ⟨e, he, hax, hen⟩ := (mem_axEntries G.toArray k a).1 hmem
    rw [at?_toArray] at he
    refine ⟨⟨e, at?_mem he, hen, hax⟩, ?_⟩
    rcases hor with rfl | hr
    · rw [he] at hd
      have hed : e = d := Option.some.inj hd
      exact Or.inl (hed ▸ hen.symm)
    · exact Or.inr (hen ▸ (reach_bwd_iff hk hd he).1 hr)
  · rintro ⟨⟨e, he, hen, hax⟩, hor⟩
    obtain ⟨k, hk'⟩ := exists_at? he
    refine ⟨(k, a), (mem_axEntries G.toArray k a).2 ⟨e, by rw [at?_toArray]; exact hk', hax, hen⟩,
      rfl, ?_, hlt⟩
    rcases hor with rfl | hr
    · exact Or.inl (num?_unique hk hd hk' rfl hen)
    · exact Or.inr ((reach_bwd_iff hk hd hk').2 (hen ▸ hr))

/-- **`axiomsOf` is `CollectAxioms`.** -/
theorem mem_axiomsOf (hk : Keyed G) {n a : String} :
    a ∈ (Graph.of G).axiomsOf n ↔
      IsAx G a ∧ (a = n ∨ Relation.TransGen (Uses G) n a) := by
  unfold Graph.axiomsOf
  cases hn : (Graph.of G).num? n with
  | none =>
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨⟨e, he, hen, -⟩, hor⟩
    rcases hor with rfl | hr
    · exact num?_none hn e he hen
    · obtain ⟨d, hd, hdn⟩ := uses_left hr
      exact num?_none hn d hd hdn
  | some i =>
    obtain ⟨d, hd, hdn⟩ := num?_at hn
    rw [mem_axOf hk hd, hdn]

/-- `hasSorry` is exactly "`sorryAx` is among the axioms", Lean's own notion of
an unfinished proof. -/
theorem hasSorry_iff (hk : Keyed G) {n : String} :
    (Graph.of G).hasSorry n = true ↔
      IsAx G sorryAxName ∧ (sorryAxName = n ∨ Relation.TransGen (Uses G) n sorryAxName) := by
  unfold Graph.hasSorry
  rw [List.contains_iff_mem, mem_axiomsOf hk]

/-! ## The facts of a repository -/

theorem mem_factsOf {f : LeanFacts.Decl} :
    f ∈ factsOf G ↔ ∃ d ∈ G, d.written = true ∧
      f = ⟨d.name, d.stmt, d.refs, (Graph.of G).axiomsOf d.name, d.isThm⟩ := by
  unfold factsOf
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨d, ⟨hd, hw⟩, rfl⟩; exact ⟨d, hd, hw, rfl⟩
  · rintro ⟨d, hd, hw, rfl⟩; exact ⟨d, ⟨hd, hw⟩, rfl⟩

/-- Every axiom a fact reports is one `CollectAxioms` would report. -/
theorem factsOf_axioms (hk : Keyed G) {f : LeanFacts.Decl} (hf : f ∈ factsOf G) {a : String} :
    a ∈ f.axioms ↔ IsAx G a ∧ (a = f.name ∨ Relation.TransGen (Uses G) f.name a) := by
  obtain ⟨d, hd, -, rfl⟩ := mem_factsOf.1 hf
  exact mem_axiomsOf hk

/-- A fact reports `sorryAx` exactly when the declaration's proof is
unfinished. -/
theorem factsOf_sorry (hk : Keyed G) {f : LeanFacts.Decl} (hf : f ∈ factsOf G) :
    LeanFacts.sorryAx ∈ f.axioms ↔ (Graph.of G).hasSorry f.name = true := by
  obtain ⟨d, hd, -, rfl⟩ := mem_factsOf.1 hf
  rw [hasSorry_iff hk]
  exact mem_axiomsOf hk

/-! ## The graph reads references by membership only

So deduplicating or reordering a declaration's references changes no answer,
which is what lets the shell drop the duplicates Lean's library terms produce
in their tens of thousands (`Shell/LeanFacts.lean`, `refNames`). -/

/-- Two reports that name the same declarations and give each the same *set*
of references define the same `Uses`. -/
theorem uses_congr_refs {G G' : Raw}
    (hr : ∀ a b, (∃ d ∈ G, d.name = a ∧ b ∈ d.refs) ↔ (∃ d ∈ G', d.name = a ∧ b ∈ d.refs))
    (hn : ∀ a, (∃ d ∈ G, d.name = a) ↔ (∃ d ∈ G', d.name = a)) (a b : String) :
    Uses G a b ↔ Uses G' a b := by
  unfold Uses
  rw [hr a b]
  constructor
  · rintro ⟨h1, e, he, hen⟩; exact ⟨h1, (hn b).1 ⟨e, he, hen⟩⟩
  · rintro ⟨h1, e, he, hen⟩; exact ⟨h1, (hn b).2 ⟨e, he, hen⟩⟩

theorem transGen_congr {r s : String → String → Prop} (h : ∀ a b, r a b ↔ s a b) {a b : String}
    (hr : Relation.TransGen r a b) : Relation.TransGen s a b := by
  induction hr with
  | single hab => exact .single ((h _ _).1 hab)
  | tail _ hkb ih => exact ih.tail ((h _ _).1 hkb)

/-- The dependencies of a declaration depend only on the reference *sets*. -/
theorem deps_congr_refs {G G' : Raw} (hk : Keyed G) (hk' : Keyed G')
    (hr : ∀ a b, (∃ d ∈ G, d.name = a ∧ b ∈ d.refs) ↔ (∃ d ∈ G', d.name = a ∧ b ∈ d.refs))
    (hn : ∀ a, (∃ d ∈ G, d.name = a) ↔ (∃ d ∈ G', d.name = a)) (n m : String) :
    m ∈ (Graph.of G).deps n ↔ m ∈ (Graph.of G').deps n := by
  rw [mem_deps hk, mem_deps hk']
  exact ⟨transGen_congr (uses_congr_refs hr hn), transGen_congr
    (fun a b => (uses_congr_refs hr hn a b).symm)⟩

/-- So do the axioms, given that the two reports call the same declarations
axioms. -/
theorem axiomsOf_congr_refs {G G' : Raw} (hk : Keyed G) (hk' : Keyed G')
    (hr : ∀ a b, (∃ d ∈ G, d.name = a ∧ b ∈ d.refs) ↔ (∃ d ∈ G', d.name = a ∧ b ∈ d.refs))
    (hn : ∀ a, (∃ d ∈ G, d.name = a) ↔ (∃ d ∈ G', d.name = a))
    (ha : ∀ a, IsAx G a ↔ IsAx G' a) (n a : String) :
    a ∈ (Graph.of G).axiomsOf n ↔ a ∈ (Graph.of G').axiomsOf n := by
  rw [mem_axiomsOf hk, mem_axiomsOf hk', ha]
  refine and_congr_right fun _ => or_congr_right ?_
  exact ⟨transGen_congr (uses_congr_refs hr hn), transGen_congr
    (fun x y => (uses_congr_refs hr hn x y).symm)⟩

/-! ## Name search and dependents -/

/-- A name and a suffix of it have the same last component, so looking only
at the candidates with `q`'s last component loses nothing. -/
theorem lastComp_refers {q n : String} (h : Refers q n) : lastComp q = lastComp n := by
  obtain ⟨hne, p, hp⟩ := h
  unfold lastComp
  rw [← hp]
  cases hq : comps q with
  | nil => exact absurd hq hne
  | cons a r =>
    rw [List.getLast?_append]
    have hs : ((a :: r).getLast?) = some ((a :: r).getLast (by simp)) :=
      List.getLast?_eq_some_getLast (by simp)
    rw [hs]
    rfl

/-- **`defs q` is the declarations `q` refers to.** -/
theorem mem_defs {q m : String} :
    m ∈ (Graph.of G).defs q ↔ (∃ d ∈ G, d.name = m) ∧ Refers q m := by
  unfold Graph.defs
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, hm⟩
    cases hd : (Graph.of G).at? i with
    | none => rw [hd] at hm; exact absurd hm (by simp)
    | some d =>
      rw [hd] at hm
      by_cases hr : Refers q d.name
      · simp only [hr, ite_true, Option.some.injEq] at hm
        exact ⟨⟨d, at?_mem hd, hm⟩, hm ▸ hr⟩
      · simp only [hr] at hm
        exact absurd hm (by simp)
  · rintro ⟨⟨d, hd, rfl⟩, hr⟩
    obtain ⟨i, hi⟩ := exists_at? hd
    refine ⟨i, ?_, by rw [hi]; simp [hr]⟩
    rw [show (Graph.of G).lasts = byLast G.toArray from rfl, mem_byLast]
    exact ⟨d, by rw [at?_toArray]; exact hi, (lastComp_refers hr).symm⟩

/-- **`sorries` is the repository's unfinished proofs.** -/
theorem mem_sorries {m : String} :
    m ∈ (Graph.of G).sorries ↔
      ∃ d ∈ G, d.name = m ∧ d.written = true ∧ (Graph.of G).hasSorry m = true := by
  unfold Graph.sorries
  simp only [Graph.of, List.mem_map, List.mem_filter, Bool.and_eq_true, List.toList_toArray]
  constructor
  · rintro ⟨d, ⟨hd, hw, hs⟩, rfl⟩; exact ⟨d, hd, rfl, hw, hs⟩
  · rintro ⟨d, hd, rfl, hw, hs⟩; exact ⟨d, ⟨hd, hw, hs⟩, rfl⟩

/-- **`dependents n` is what depends on `n`.** -/
theorem mem_dependents (hk : Keyed G) {n m : String} :
    m ∈ (Graph.of G).dependents n ↔ Relation.TransGen (Uses G) m n := by
  unfold Graph.dependents
  cases hn : (Graph.of G).num? n with
  | none =>
    simp only [List.not_mem_nil, false_iff]
    intro h
    obtain ⟨d, hd, hdn⟩ := uses_right h
    exact num?_none hn d hd hdn
  | some i =>
    obtain ⟨d, hd, hdn⟩ := num?_at hn
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨j, hj, hm⟩
      rw [mem_reach, transGen_bwd] at hj
      cases he : (Graph.of G).at? j with
      | none => rw [he] at hm; exact absurd hm (by simp)
      | some e =>
        rw [he] at hm
        simp only [Option.map_some, Option.some.injEq] at hm
        obtain ⟨d', he', hu⟩ := edge_to_uses hk he hj
        have : d' = d := Option.some.inj (he'.symm.trans hd)
        rw [← hm, ← hdn, ← this]
        exact hu
    · intro h
      obtain ⟨e, he, hen⟩ := uses_left h
      obtain ⟨j, hj⟩ := exists_at? he
      refine ⟨j, ?_, by rw [hj]; simp [hen]⟩
      rw [mem_reach, transGen_bwd]
      obtain ⟨k, e', hk', hen', hjk⟩ := uses_to_edge hk hj (hen ▸ h)
      have : k = i := num?_unique hk hk' hd hen' hdn
      exact this ▸ hjk

end Mochi.Facts
