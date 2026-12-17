import Mochi.Foot.ColdKeysTasks

/-! The raw planning fork inherits task-manager state but no worker threads.
Keep regular task batches in the parent; the fork uses the same sequential
checker. This changes scheduling only, not the complete optional flags table. -/
namespace Mochi.Foot.ForkFlags
open Mochi Mochi.Impl Mochi.Impl.Fast

@[noinline] def cold (cache : KeyCache) (R : Rd) :
    Option (List (ChangeId × List Flag)) := do
  unless ColdRows.mainOK cache R do none
  let bad ← TreeQueryCold.collect cache R (ColdBad.keys cache R)
    (Array.replicate R.main.size false)
  pure (ColdRowsAnc.rows cache R bad)

theorem cold_eq (cache : KeyCache) (R : Rd) :
    cold cache R = ColdKeysTasks.cold cache R := by
  rw [ColdKeysTasks.cold_eq]
  rfl

#print axioms cold_eq
end Mochi.Foot.ForkFlags
