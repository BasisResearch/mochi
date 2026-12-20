import Mochi.Decl.Statements

/-!
# Slice 1 of the implementation: the derived declaration layer

D1, decided by Kiran on 2026-12-19: the declaration layer is **derived over the
`Lines` kind**, with no new store kind. So nothing here changes `kindOf`, the
store, or any existing statement; a layer is a *view* of a file's line ids,
exactly as `Search.Decl.ids` already is.

This slice is the part the rest rests on: splitting a file's line ids into
declaration units and context, and the lemmas that say the split is a partition.
Everything is proved; the file has no `sorry`, no `axiom` beyond the standard
ones, and no `native_decide`.

The units themselves come from the extractor (D2: Lean's elaborator, with C9's
classifier as the measurement stand-in). What this file owns is the *bookkeeping*
over whatever unit list the extractor returns: which unit a line belongs to, that
no line belongs to two, and that units and context cover the file.
-/

namespace Mochi.Decl.Layer

open Mochi.Decl.Statements

/-- The line ids a layer's units claim, in file order. -/
def unitIds (L : Layer) : List Lines.OpId := L.units.flatMap (·.ids)

/-- The unit of `L` that claims line `y`, if any. -/
def ownerOf (L : Layer) (y : Lines.OpId) : Option DKey :=
  (L.units.find? fun u => u.ids.contains y).map (·.key)

/-- A layer covers a document: every line is in exactly one unit or in context,
and nothing is claimed twice. The invariant the rest of the design assumes, and
the one `LayerDistinct` on its own does not give — that one rules out duplicate
keys and overlapping units, this one ties the layer to an actual document. -/
structure Covers (L : Layer) (d : List Lines.OpId) : Prop where
  /-- Every line of the document is claimed exactly once: by a unit, or by
  context, never both and never neither. -/
  claimed : ∀ y ∈ d, (y ∈ unitIds L ∧ y ∉ L.ctx) ∨ (y ∉ unitIds L ∧ y ∈ L.ctx)
  /-- Nothing outside the document is claimed. -/
  bounded : ∀ y, y ∈ unitIds L ∨ y ∈ L.ctx → y ∈ d
  /-- Units do not overlap. -/
  disjoint : ∀ u ∈ L.units, ∀ v ∈ L.units, u.key ≠ v.key → ∀ y ∈ u.ids, y ∉ v.ids
  /-- Keys are distinct. -/
  keys : (L.units.map (·.key)).Nodup

theorem mem_unitIds {L : Layer} {y : Lines.OpId} :
    y ∈ unitIds L ↔ ∃ u ∈ L.units, y ∈ u.ids := by
  simp [unitIds, List.mem_flatMap]

/-- Distinct keys make a unit determined by its key. -/
theorem eq_of_key_eq {l : List DUnit} (h : (l.map (·.key)).Nodup)
    {u v : DUnit} (hu : u ∈ l) (hv : v ∈ l) (hk : u.key = v.key) : u = v := by
  induction l with
  | nil => cases hu
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    obtain ⟨hnot, htail⟩ := h
    rcases List.mem_cons.1 hu with rfl | hu' <;> rcases List.mem_cons.1 hv with rfl | hv'
    · rfl
    · exact absurd ⟨v, hv', hk.symm⟩ hnot
    · exact absurd ⟨u, hu', hk⟩ hnot
    · exact ih htail hu' hv'

/-- A line in a unit is not in context. -/
theorem not_ctx_of_unit {L : Layer} {d : List Lines.OpId} (h : Covers L d)
    {u : DUnit} (hu : u ∈ L.units) {y : Lines.OpId} (hy : y ∈ u.ids) : y ∉ L.ctx := by
  have hin : y ∈ unitIds L := mem_unitIds.2 ⟨u, hu, hy⟩
  rcases h.claimed y (h.bounded y (Or.inl hin)) with ⟨_, hc⟩ | ⟨hn, _⟩
  · exact hc
  · exact absurd hin hn

/-- A context line is in no unit. -/
theorem not_unit_of_ctx {L : Layer} {d : List Lines.OpId} (h : Covers L d)
    {y : Lines.OpId} (hy : y ∈ L.ctx) : y ∉ unitIds L := by
  rcases h.claimed y (h.bounded y (Or.inr hy)) with ⟨_, hc⟩ | ⟨hn, _⟩
  · exact absurd hy hc
  · exact hn

/-- **`ownerOf` finds the unit that claims a line, and only that unit.** The
bookkeeping lemma the read and write sets rest on: a line belongs to at most one
declaration, so attributing an operation to a declaration is well defined. -/
theorem ownerOf_eq {L : Layer} {d : List Lines.OpId} (h : Covers L d)
    {u : DUnit} (hu : u ∈ L.units) {y : Lines.OpId} (hy : y ∈ u.ids) :
    ownerOf L y = some u.key := by
  unfold ownerOf
  cases hf : L.units.find? (fun v => v.ids.contains y) with
  | none =>
    exact absurd (by simpa using hy : (u.ids.contains y) = true)
      (by simpa using List.find?_eq_none.1 hf u hu)
  | some v =>
    have hv : v ∈ L.units := List.mem_of_find?_eq_some hf
    have hyv : y ∈ v.ids := by simpa using List.find?_some hf
    simp only [Option.map_some]
    by_cases hk : v.key = u.key
    · rw [hk]
    · exact absurd hyv (h.disjoint u hu v hv (Ne.symm hk) y hy)

/-- **`ownerOf` is `none` exactly on context lines.** -/
theorem ownerOf_eq_none {L : Layer} {d : List Lines.OpId} (h : Covers L d)
    {y : Lines.OpId} (hy : y ∈ d) : ownerOf L y = none ↔ y ∈ L.ctx := by
  constructor
  · intro hn
    rcases h.claimed y hy with ⟨hin, _⟩ | ⟨_, hc⟩
    · obtain ⟨u, hu, hyu⟩ := mem_unitIds.1 hin
      rw [ownerOf_eq h hu hyu] at hn
      exact absurd hn (by simp)
    · exact hc
  · intro hc
    have hnu : y ∉ unitIds L := not_unit_of_ctx h hc
    unfold ownerOf
    cases hf : L.units.find? (fun v => v.ids.contains y) with
    | none => rfl
    | some v =>
      exact absurd (mem_unitIds.2 ⟨v, List.mem_of_find?_eq_some hf,
        by simpa using List.find?_some hf⟩) hnu

/-- `Covers` gives `LayerDistinct`: the statements written against the weaker
invariant still apply. -/
theorem layerDistinct_of_covers {L : Layer} {d : List Lines.OpId} (h : Covers L d) :
    LayerDistinct L := ⟨h.keys, h.disjoint⟩

/-! ## The units a change touches -/

/-- The declaration keys a list of line operations touches, with P1's edge rule
(`Statements.touches`, which uses `Decl.edgeAtoms`). This is the **write set** at
declaration granularity. -/
def touchedKeys (L : Layer) (ops : List Lines.Op) : List DKey :=
  (L.units.filter fun u => ops.any (touches u)).map (·.key)

theorem mem_touchedKeys {L : Layer} {ops : List Lines.Op} {k : DKey} :
    k ∈ touchedKeys L ops ↔ ∃ u ∈ L.units, u.key = k ∧ ops.any (touches u) = true := by
  simp only [touchedKeys, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨u, ⟨hu, ha⟩, rfl⟩; exact ⟨u, hu, rfl, ha⟩
  · rintro ⟨u, hu, rfl, ha⟩; exact ⟨u, ⟨hu, ha⟩, rfl⟩

/-- **An untouched declaration is not in the write set.** The form the staleness
rule uses: if no operation of the change touches `u`, its key is absent, so no
reader of `u` is flagged through this change. -/
theorem not_mem_touchedKeys {L : Layer} {ops : List Lines.Op} {u : DUnit}
    (hu : u ∈ L.units) (hkeys : (L.units.map (·.key)).Nodup)
    (h : ∀ o ∈ ops, touches u o = false) : u.key ∉ touchedKeys L ops := by
  intro hmem
  obtain ⟨v, hv, hkv, ha⟩ := mem_touchedKeys.1 hmem
  obtain ⟨o, ho, hto⟩ := List.any_eq_true.1 ha
  rw [eq_of_key_eq hkeys hv hu hkv] at hto
  exact absurd hto (by simp [h o ho])

/-! ## Sanity checks -/

private def uA : DUnit := ⟨⟨["A.lean"], ["A", "f"], 0⟩, "def", [], [], [[102]], [], [1, 2], 0⟩
private def uB : DUnit := ⟨⟨["A.lean"], ["A", "g"], 0⟩, "theorem", [], [], [[103]], [], [3, 4], 2⟩
private def L2 : Layer := ⟨[uA, uB], [5]⟩

#guard unitIds L2 == [1, 2, 3, 4]
#guard ownerOf L2 3 == some uB.key
#guard ownerOf L2 5 == none
#guard ownerOf L2 9 == none
-- a delete inside uB touches uB and nothing else
#guard touchedKeys L2 [⟨7, .del 3, []⟩] == [uB.key]
-- An insert *between* two declarations, anchored on the last line of uA and the
-- first line of uB, touches NEITHER. That is the whole point of P1's edge rule:
-- `edgeAtoms` drops an insert's up anchor at a unit's last line and its down
-- anchor at a unit's first line, so adding a declaration between two others does
-- not flag either of them. (My first version of this guard asserted `[uA.key]`
-- and was wrong.)
#guard touchedKeys L2 [⟨7, .ins (.atom 2) (.atom 3), []⟩] == ([] : List DKey)
-- An insert strictly inside uA, between its two lines, does touch uA.
#guard touchedKeys L2 [⟨7, .ins (.atom 1) (.atom 2), []⟩] == [uA.key]

#print axioms ownerOf_eq
#print axioms ownerOf_eq_none
#print axioms not_ctx_of_unit
#print axioms not_unit_of_ctx
#print axioms layerDistinct_of_covers
#print axioms mem_touchedKeys
#print axioms not_mem_touchedKeys

end Mochi.Decl.Layer
