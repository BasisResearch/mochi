import Mochi.Decl.StaleD

/-!
# C25-E (A): declaration reads stored with the change

C25-E-D1 (A), accepted by the lead on 2026-12-10. The engine recomputes each
landing's flags at replay from the stored changes, so the per-declaration stale
flag (P2, `StaleD`) can be the engine's own only if each landing's declaration
reads are stored with it. They are stored as read paths:

    "@decl" :: a :: b :: span… ++ "" :: key

(`drEnc`: the declaration's first and last line, the lines of its span, an empty
separator that no number's text is, and the file key). Nothing is parsed back to
numbers: the engine reads a stored path as footprint keys (`readKeys`), which
are strings already (`StaleD.tagKey`), so `readKeys_enc`: the keys of a stored
declaration read are exactly the keys `StaleD.rdKeys` gives it. A plain read path
is its path key, as in `StaleD.rKeys`.

`fpOfS` is a stored change's footprint: its own line ops' keys (`StaleD.wKeys`)
and its stored reads' keys. Proved (standard axioms):

* `staleS_iff`: for a change whose stored reads are plain paths `P` (none starts
  with "@decl") followed by `D.map drEnc`, the engine's stale flag on footprints
  (`Stale ⟨S.map fpOfS, M⟩ (fpOfS c)`) is `StaleD S M {c with reads := P} [] D`:
  P2's flag, through `fpStaleD_iff`.
* `staleS_old`: a change with no "@decl" reads (every change stored before
  C25-E) keeps its per-path flag: `Stale ⟨S.map fpOfS, M⟩ (fpOfS c) ↔ Stale ⟨S, M⟩ c`,
  so the kept flags table's old rows are still the engine's (mochid2's condition (2)).

* `storedFlags_ok`: the engine's flags on the stored footprints are `FlagsOK`, and
  stale is among them iff `StaleD` (as `declFlagsD_ok`, now for what replay sees).

Brute force first: `tools/decl_staleD_check.py` (stored mode: reads stored as plain
paths and `drEnc` entries, read back by `readKeys`, against `StaleD` from its
definition, and old changes against the per-path flag; a mutant without the edge
exceptions fails).

Left for the wiring (mochid2's OK on the engine part): `replay` takes the stale
bit from `storedFlags` (the engine runs on `S.map fpOfS` for staleness, as
`declFlagsD` does today beside it), and `land` stores what follows. What `land` stores is P2's read set: for a Lean file the parser reads, its
declaration reads (`declReads`' spans) and not the path; every other read path as
today. The table's header moves to `mochi-flags 2` with it (condition (1)).
-/

namespace Mochi.Decl

open Mochi.Impl Mochi.Impl.Agent Mochi.Lines

/-- A declaration read, stored as a read path. -/
def drEnc (r : DRead) : Path :=
  "@decl" :: toString r.a :: toString r.b :: (r.span.map toString ++ "" :: r.key)

/-- Split a stored span from its key at the first empty component. -/
def splitSep : List String → List String × List String
  | [] => ([], [])
  | "" :: k => ([], k)
  | y :: l => let r := splitSep l; (y :: r.1, r.2)

/-- The footprint keys a stored read path reads. -/
def readKeys : Path → List Path
  | "@decl" :: a :: b :: rest =>
    let (sp, k) := splitSep rest
    sp.flatMap fun y => ["d" :: y :: k, "i" :: y :: k] ++
      (if y = b then [] else ["u" :: y :: k]) ++ (if y = a then [] else ["v" :: y :: k])
  | p => [pathKey p]

/-- A stored change's footprint: its own line ops' keys, and its stored reads' keys. -/
def fpOfS (c : Change R) : Change fpReg :=
  ⟨c.id, c.deps, (wKeys c).map fun k => (⟨k, ()⟩ : Edit fpReg), c.reads.flatMap readKeys, c.info⟩

theorem toString_ne_empty (n : Nat) : toString n ≠ "" := by
  intro h
  have := congrArg String.length h
  simp at this

theorem splitSep_enc (span : List Nat) (k : List String) :
    splitSep (span.map toString ++ "" :: k) = (span.map toString, k) := by
  induction span with
  | nil => simp [splitSep]
  | cons y l ih =>
    simp only [List.map_cons, List.cons_append]
    rw [splitSep.eq_def]
    split
    · rename_i h; exact absurd h (by simp)
    · rename_i h; exact absurd (List.cons.inj h).1 (toString_ne_empty y)
    · rename_i y' l' _ h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      simp [ih]

theorem toString_eq_iff {x y : Nat} : toString x = toString y ↔ x = y :=
  ⟨fun h => Nat.repr_injective h, fun h => h ▸ rfl⟩

/-- **A stored declaration read reads exactly `rdKeys`' keys.** -/
theorem readKeys_enc (r : DRead) : readKeys (drEnc r) = rdKeys r := by
  unfold readKeys drEnc rdKeys
  simp only [splitSep_enc, List.flatMap_map]
  congr 1
  funext y
  simp only [tagKey, toString_eq_iff]

/-- A plain read path (not starting with "@decl") reads its path key. -/
theorem readKeys_plain {p : Path} (h : p.head? ≠ some "@decl") : readKeys p = [pathKey p] := by
  unfold readKeys
  split
  · simp at h
  · rfl

theorem fpOfS_writes (c : Change R) : (fpOfS c).writes = wKeys c := by
  simp [fpOfS, Change.writes, List.map_map, Function.comp_def]

/-- Footprint staleness depends only on ids, dependencies, the other changes'
writes, and which keys the landing reads. -/
theorem stale_map_congr {S : List (Change R)} {M : List ChangeId} {f g : Change R → Change fpReg}
    (hfi : ∀ d, (f d).id = d.id) (hgi : ∀ d, (g d).id = d.id)
    (hfd : ∀ d, (f d).deps = d.deps) (hgd : ∀ d, (g d).deps = d.deps)
    (hw : ∀ d, (f d).writes = (g d).writes) {x y : Change fpReg} (hxy : x.id = y.id)
    (hr : ∀ k, k ∈ x.reads ↔ k ∈ y.reads) :
    Stale (⟨S.map f, M⟩ : Mochi.Repo fpReg) x ↔ Stale (⟨S.map g, M⟩ : Mochi.Repo fpReg) y := by
  unfold Stale
  constructor
  · rintro ⟨c', hc', hnp, hne, p, hp, hwr⟩
    obtain ⟨hcs, hcm⟩ := Store.mem_landed.1 hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hcs
    refine ⟨g d, Store.mem_landed.2 ⟨List.mem_map_of_mem hd, by rw [hgi, ← hfi]; exact hcm⟩,
      fun h => hnp ?_, by rw [hgi, ← hxy, ← hfi d]; exact hne, p, (hr p).1 hp, by rw [← hw]; exact hwr⟩
    rw [hfi, hxy]; rw [hgi] at h
    exact (inPast_fp hfi hfd).2 ((inPast_fp hgi hgd).1 h)
  · rintro ⟨c', hc', hnp, hne, p, hp, hwr⟩
    obtain ⟨hcs, hcm⟩ := Store.mem_landed.1 hc'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hcs
    refine ⟨f d, Store.mem_landed.2 ⟨List.mem_map_of_mem hd, by rw [hfi, ← hgi]; exact hcm⟩,
      fun h => hnp ?_, by rw [hfi, hxy, ← hgi d]; exact hne, p, (hr p).2 hp, by rw [hw]; exact hwr⟩
    rw [hgi, ← hxy]; rw [hfi] at h
    exact (inPast_fp hgi hgd).2 ((inPast_fp hfi hfd).1 h)

/-- **The engine's stale flag on stored reads is P2's** (`StaleD`): for a change
whose stored reads are plain paths `P` then the declaration reads `D`. -/
theorem staleS_iff {S : List (Change R)} {M : List ChangeId} {c : Change R} {P : List Path}
    {D : List DRead} (hP : ∀ p ∈ P, p.head? ≠ some "@decl") (hc : c.reads = P ++ D.map drEnc) :
    Stale (⟨S.map fpOfS, M⟩ : Mochi.Repo fpReg) (fpOfS c) ↔
      StaleD S M { c with reads := P } [] D := by
  let c₀ : Change R := { c with reads := P }
  rw [← fpStaleD_iff (S := S) (M := M) (c := c₀) (L := []) (D := D)]
  apply stale_map_congr
  · intro d; rfl
  · intro d; simp only [c₀]; split <;> rfl
  · intro d; rfl
  · intro d; simp only [c₀]; split <;> rfl
  · intro d
    rw [fpOfS_writes]
    simp only [c₀]
    split <;> rw [fpChangeD_writes]
  · rfl
  · intro k
    have hf : P.filter (fun p => decide (p ∉ ([] : List Path))) = P :=
      List.filter_eq_self.2 (fun _ _ => by simp)
    simp only [fpOfS, fpChangeD, rKeys, c₀, hc, hf, List.flatMap_append, List.mem_append,
      List.flatMap_map, readKeys_enc]
    constructor
    · rintro (h | h)
      · obtain ⟨p, hp, hk⟩ := List.mem_flatMap.1 h
        rw [readKeys_plain (hP p hp), List.mem_singleton] at hk
        exact .inl (hk ▸ List.mem_map_of_mem hp)
      · exact .inr h
    · rintro (h | h)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
        exact .inl (List.mem_flatMap.2 ⟨p, hp, by rw [readKeys_plain (hP p hp)]; simp⟩)
      · exact .inr h

/-- **A change stored before C25-E keeps its per-path flag** (no "@decl" reads):
the kept flags table's old rows are still the engine's. -/
theorem staleS_old {S : List (Change R)} {M : List ChangeId} {c : Change R}
    (h : ∀ p ∈ c.reads, p.head? ≠ some "@decl") :
    Stale (⟨S.map fpOfS, M⟩ : Mochi.Repo fpReg) (fpOfS c) ↔ Stale (⟨S, M⟩ : Mochi.Repo R) c := by
  rw [staleS_iff (P := c.reads) (D := []) h (by simp)]
  have hc : ({ c with reads := c.reads } : Change R) = c := rfl
  rw [hc]
  unfold StaleD Stale
  simp

/-- The engine's flags for landing `c` on the stored footprints. -/
def storedFlags (S : List (Change R)) (M : List ChangeId) (c : Change R) : Except Err (List Flag) :=
  Generic.landFlags fpB (S.map fpOfS) M (fpOfS c)

/-- **The engine's flags on stored reads are the spec's, and stale is P2's.** -/
theorem storedFlags_ok {S : List (Change R)} {M : List ChangeId} {c : Change R} {P : List Path}
    {D : List DRead} {fs : List Flag} (hP : ∀ p ∈ P, p.head? ≠ some "@decl")
    (hrd : c.reads = P ++ D.map drEnc) (hc : c ∈ S) (h : storedFlags S M c = .ok fs) :
    FlagsOK (⟨S.map fpOfS, M⟩ : Mochi.Repo fpReg) (fpOfS c) fs ∧
      (Flag.stale ∈ fs ↔ StaleD S M { c with reads := P } [] D) := by
  have ok := Generic.landFlags_ok (List.mem_map_of_mem hc) h
  exact ⟨ok, ok.stale.trans (staleS_iff hP hrd)⟩

#guard readKeys (drEnc ⟨["f", "7"], 3, 5, [3, 4, 5]⟩) ==
  rdKeys ⟨["f", "7"], 3, 5, [3, 4, 5]⟩
#guard readKeys ["A.lean"] == [pathKey ["A.lean"]]

end Mochi.Decl
