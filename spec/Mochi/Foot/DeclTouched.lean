import Mochi.Foot.DeclEmpty
import Mochi.Hot.DeclSupport

/-! Read-side analogue of the existing loaded declaration skip. An actual
scan of live Lean-file line IDs checks disjointness before parsing their text. -/
namespace Mochi.Foot.DeclTouched
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def touches (v : ReplyRd.View) (c : Change R) : Bool :=
  let ids := Std.HashSet.ofList (touched c)
  (ReplyRd.livePairs v).any fun (f,p) => Search.isLeanPath p &&
    ((v.lines f).getD []).any (fun x => ids.contains x.1)

theorem clear (v : ReplyRd.View) (c : Change R) (h : touches v c = false) :
    ∀ d ∈ ReplyRd.declsV v, ∀ i ∈ d.ids, i ∉ touched c := by
  intro d hd i hi
  obtain ⟨⟨f,p⟩,hp,hd⟩ := List.mem_flatMap.1 hd
  dsimp only at hd
  by_cases hl : Search.isLeanPath p = true
  · simp only [hl,↓reduceIte] at hd
    cases hf : v.lines f with
    | none => simp [hf] at hd
    | some ls =>
      have hc := (List.any_eq_false.1 h) (f,p) hp
      simp only [hl,Bool.true_and,hf,Option.getD_some] at hc
      have all : ∀ x ∈ ls, x.1 ∉ touched c := by
        intro x hx
        have hv := (List.any_eq_false.1 (Bool.eq_false_iff.2 hc)) x hx
        simpa only [Std.HashSet.contains_ofList,List.contains_eq_mem,decide_eq_true_eq] using hv
      rw [hf] at hd
      exact Search.DeclSupport.fileDecls (P := fun i => i ∉ touched c) p ls all d hd i hi
  · simp [hl] at hd

def indexed (v : ReplyRd.View) (c : Change R) (span : List String → List Nat → List Nat) :
    List (Nat × String) :=
  if touches v c then ReplyRd.declReadsV v c span else []

theorem indexed_eq (v : ReplyRd.View) (c : Change R) (span : List String → List Nat → List Nat) :
    indexed v c span = ReplyRd.declReadsV v c span := by
  unfold indexed
  split
  · rfl
  · next hn =>
    have hc := clear v c (Bool.eq_false_iff.2 hn)
    have hz (j : Nat) : (((ReplyRd.declsV v)[j]?).map fun d => d.ids.any (· ∈ touched c)).getD false = false := by
      cases hg : (ReplyRd.declsV v)[j]? with
      | none => rfl
      | some d =>
        simp only [Option.map_some,Option.getD_some]
        apply List.any_eq_false.mpr
        intro i hi
        simpa using hc d (List.mem_of_getElem? hg) i hi
    unfold ReplyRd.declReadsV
    simp only [hz]
    simp

def fast (v : ReplyRd.View) (c : Change R) (span : List String → List Nat → List Nat) :
    List (Nat × String) :=
  if (touched c).isEmpty then [] else indexed v c span

theorem fast_eq (v : ReplyRd.View) (c : Change R) (span : List String → List Nat → List Nat) :
    fast v c span = DeclEmpty.fast v c span := by
  simp only [fast,DeclEmpty.fast,indexed_eq]

@[csimp] theorem empty_eq_fast : @DeclEmpty.fast = @fast := by
  funext v c span
  exact (fast_eq v c span).symm

#print axioms clear
#print axioms indexed_eq
#print axioms fast_eq
#print axioms empty_eq_fast
end Mochi.Foot.DeclTouched
