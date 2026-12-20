import Mochi.Decl.Statements
open Mochi Mochi.Decl.Statements

/-- The review's finding 7, proved: `leLexFst` holds in BOTH directions between
the two longest valid alignments of `[A] -> [A,A]`, so it cannot separate them
and `CanonicalUnique` is false. -/
theorem leLexFst_cannot_separate :
    leLexFst [(0,0)] [(0,1)] ∧ leLexFst [(0,1)] [(0,0)] := by
  constructor <;> (unfold leLexFst; exact Or.inr ⟨rfl, trivial⟩)

/-- Both are valid, and no valid alignment is longer. -/
theorem both_valid_and_longest :
    Impl.validPairs [[65]] [[65],[65]] [(0,0)] = true ∧
    Impl.validPairs [[65]] [[65],[65]] [(0,1)] = true ∧
    Impl.validPairs [[65]] [[65],[65]] [(0,0),(0,1)] = false := by
  refine ⟨by decide, by decide, by decide⟩

#print axioms leLexFst_cannot_separate
#print axioms both_valid_and_longest
