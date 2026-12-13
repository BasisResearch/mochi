import Mochi.Impl.Fast.SnapshotBA
import Mochi.Hot.DeclSupport
import Mochi.Hot.ResolveOwn

/-! A candidate that touches no line of a Lean file has no declaration reads.
Check ids before constructing and parsing all declaration texts. -/
namespace Mochi.Impl.Agent.DeclSkip
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Forge

def touches (v : FView) (c : Change R) : Bool :=
  let ids := Std.HashSet.ofList (touched c)
  (livePairs v).any fun (f, p) => Search.isLeanPath p &&
    ((v.fileLinesA f).getD []).any (fun x => ids.contains x.1)

theorem clear (v : FView) (c : Change R) (h : touches v c = false) :
    ∀ d ∈ declsV v, ∀ i ∈ d.ids, i ∉ touched c := by
  intro d hd i hi
  obtain ⟨⟨f, p⟩, hp, hd⟩ := List.mem_flatMap.1 hd
  dsimp only at hd
  by_cases hl : Search.isLeanPath p = true
  · simp only [hl, ↓reduceIte] at hd
    cases hf : v.fileLinesA f with
    | none => simp [fileLines_A, hf] at hd
    | some ls =>
      have hc := (List.any_eq_false.1 h) (f, p) hp
      simp only [hl, Bool.true_and, hf, Option.getD_some] at hc
      have all : ∀ x ∈ ls, x.1 ∉ touched c := by
        intro x hx
        have hv := (List.any_eq_false.1 (Bool.eq_false_iff.2 hc)) x hx
        simpa only [Std.HashSet.contains_ofList, List.contains_eq_mem, decide_eq_true_eq] using hv
      have ho : ∀ x ∈ ls.map BA.entL, x.1 ∉ touched c := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact all y hy
      rw [fileLines_A, hf] at hd
      exact Search.DeclSupport.fileDecls (P := fun i => i ∉ touched c) p (ls.map BA.entL) ho d hd i hi
  · simp [hl] at hd

def indexed (v : FView) (c : Change R) (span : List String → List Nat → List Nat) : List (Nat × String) :=
  if touches v c then declReadsIndexed v c span else []

theorem indexed_eq (v : FView) (c : Change R) (span : List String → List Nat → List Nat) :
    indexed v c span = declReadsV v c span := by
  unfold indexed
  split
  · exact declReadsIndexed_eq v c span
  · next hn =>
    have hc := clear v c (Bool.eq_false_iff.2 hn)
    have hz (j : Nat) : (((declsV v)[j]?).map fun d => d.ids.any (· ∈ touched c)).getD false = false := by
      cases hg : (declsV v)[j]? with
      | none => rfl
      | some d =>
        simp only [Option.map_some, Option.getD_some]
        apply List.any_eq_false.mpr
        intro i hi
        simpa using hc d (List.mem_of_getElem? hg) i hi
    unfold declReadsV
    simp only [hz]
    simp

/-- Keep the existing no-edit shortcut before the new metadata-only test. -/
def reads (v : FView) (c : Change R) (span : List String → List Nat → List Nat) : List (Nat × String) :=
  if c.edits.isEmpty then [] else indexed v c span

theorem reads_eq (v : FView) (c : Change R) (span : List String → List Nat → List Nat) :
    reads v c span = ResolveOwn.declReadsCheap v c span := by
  unfold reads ResolveOwn.declReadsCheap
  simp only [indexed_eq]

#print axioms reads_eq
end Mochi.Impl.Agent.DeclSkip
