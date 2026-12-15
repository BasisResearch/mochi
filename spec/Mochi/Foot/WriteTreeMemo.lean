import Mochi.Foot.UFlatRetry

/-! Only tree roots are retained in one landing attempt. File graphs keep
their existing bounded lifetimes; their line reads use the canonical table. -/
namespace Mochi.Foot.WriteTreeMemo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote

@[noinline] def reader (R : Rd) (n : ChangeId) : Rd :=
  let head := Thunk.mk fun _ => R.head treePath
  let base := Thunk.mk fun _ => R.snap n treePath
  {R with head := (fun p => if p = treePath then head.get else R.head p)
          snap := (fun c p => if c = n ∧ p = treePath then base.get else R.snap c p)}

theorem reader_eq (R : Rd) (n : ChangeId) : reader R n = R := by
  have hh : (fun p => if p = treePath then
      (Thunk.mk fun _ => R.head treePath).get else R.head p) = R.head := by
    funext p
    by_cases hp : p = treePath <;> simp [hp,Thunk.get]
  have hs : (fun c p => if c = n ∧ p = treePath then
      (Thunk.mk fun _ => R.snap n treePath).get else R.snap c p) = R.snap := by
    funext c p
    by_cases h : c = n ∧ p = treePath
    · rcases h with ⟨rfl,rfl⟩
      simp [Thunk.get]
    · simp [h]
  unfold reader
  dsimp only
  rw [hh,hs]

def store (inp : InputB) (D : StoreRd) : StoreRd :=
  match Base.parse inp.base.toList with
  | some (.change n) => {D with reads := reader D.reads n}
  | _ => D

theorem store_eq (inp : InputB) (D : StoreRd) : store inp D = D := by
  unfold store
  split <;> simp only [reader_eq] <;> rfl

#print axioms reader_eq
#print axioms store_eq
end Mochi.Foot.WriteTreeMemo
