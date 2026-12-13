import Mochi.Disk.StoreRd

namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- The invariant identifies headIs's snapshot with the head. Avoid replaying
all historical snapshots when a checkout asks for that exact snapshot. -/
def tipRead (R : Rd) : Rd :=
  {R with snap := fun i p => if R.headIs = some i then R.head p else R.snap i p}

theorem tipRead_eq {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) :
    tipRead R = R := by
  have h : (fun i p => if R.headIs = some i then R.head p else R.snap i p) = R.snap := by
    funext i p
    split
    · next hi =>
      have hs : st.headIs = some i := hR.headIs.symm.trans hi
      obtain ⟨hm,he⟩ := I.headIs i hs
      exact (hR.head p).trans ((he p).trans (hR.snap i hm p).symm)
    · rfl
  unfold tipRead
  rw [h]

theorem tipRead_agrees {R : Rd} {st : FState} (I : st.Inv) (hR : R.Agrees st) :
    (tipRead R).Agrees st := by rw [tipRead_eq I hR]; exact hR

#print axioms tipRead_eq
end Mochi.Foot
