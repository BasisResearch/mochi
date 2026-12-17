import Mochi.Foot.GroupedOps
import Mochi.Foot.RetryKeys

/-! Cold flags read the same key writers many times. Build their ordered lists
once from compact key metadata, avoiding repeated mapped-delta object decodes. -/
namespace Mochi.Foot.ColdWriterCache
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Disk

def step (cache : KeyCache) (R : Rd) (i : ChangeId)
    (m : Std.HashMap Path (List ChangeId)) : Std.HashMap Path (List ChangeId) :=
  match readKeysCache R.obj cache i with
  | none => m
  | some k => (FState.dedupT (expandWriteRuns k.writes) ∅).foldl
      (fun m p => m.insert p (i :: m.getD p [])) m

theorem step_eq (cache : KeyCache) (R : Rd) (hc : cache.Valid R) (i m) :
    step cache R i m = writerStepGrouped R.obj i m := by
  unfold step writerStepGrouped
  rw [KeyCache.read_eq cache R hc]
  cases ho : R.obj i <;> simp [ho,changeKeys,expandWriteRuns_eq]

@[noinline] def writers (cache : KeyCache) (R : Rd) : Std.HashMap Path (List ChangeId) :=
  R.storeOrder.toList.foldr (step cache R) {}

theorem writers_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) : writers cache R = writersIx st := by
  have hs : step cache R = writersStep st := by
    funext i m
    rw [step_eq cache R hc,writerStepGrouped_eq]
    simp only [stepG,writersStep,hR.obj]
    rfl
  simp only [writers,writersIx,hs,hR.storeOrder,Array.foldr_toList]

@[noinline] def prepare (cache : KeyCache) (R : Rd) : Rd :=
  let w := writers cache R
  {R with writers := fun p => w.getD p []}

theorem prepare_eq {R : Rd} {st : FState} (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) : prepare cache R = R := by
  have hw : (fun p => (writers cache R).getD p []) = R.writers := by
    funext p
    rw [writers_eq hR cache hc,hR.writers]
  simp only [prepare,hw]

#print axioms step_eq
#print axioms writers_eq
#print axioms prepare_eq
end Mochi.Foot.ColdWriterCache
