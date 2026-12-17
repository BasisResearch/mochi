import Mochi.Foot.ConflictsStream
import Mochi.Foot.ResolveRoots
import Mochi.Foot.ConflictsBound

/-! A direct conflicts reply shares its exact tree root for one request.
File graphs retain the existing streamed lifetimes. -/
namespace Mochi.Foot.ConflictsMemo

@[noinline] def plan (R : Rd) (rows : List (Mochi.ChangeId × List Mochi.Flag))
    (json : Bool) : Mochi.Remote.Plan :=
  ConflictsStream.plan (ResolveRoots.memoRoot {} R) rows json

theorem plan_eq (R : Rd) (rows : List (Mochi.ChangeId × List Mochi.Flag)) (json : Bool) :
    plan R rows json = ConflictsStream.plan R rows json := by
  rw [plan,ResolveRoots.memoRoot_eq]

@[noinline] def planKeys (cache : KeyCache) (R : Rd)
    (rows : List (Mochi.ChangeId × List Mochi.Flag)) (json : Bool) : Mochi.Remote.Plan :=
  ConflictsBound.planKeys cache (ResolveRoots.memoRoot {} R) rows json

theorem planKeys_eq (cache : KeyCache) {R : Rd} {st : Mochi.Impl.Fast.FState}
    (h : R.Agrees st) (I : st.Inv) (hc : cache.Valid R)
    (rows : List (Mochi.ChangeId × List Mochi.Flag)) (json : Bool) :
    planKeys cache R rows json = plan R rows json := by
  rw [planKeys,ResolveRoots.memoRoot_eq,ConflictsBound.planKeys_eq cache R hc,
    plan,ResolveRoots.memoRoot_eq]
  exact (ConflictsBound.plan_eq h I rows json).trans (ConflictsStream.plan_eq h I rows json).symm

theorem planKeys_eq_stream (cache : KeyCache) {R : Rd} {st : Mochi.Impl.Fast.FState}
    (h : R.Agrees st) (I : st.Inv) (hc : cache.Valid R)
    (rows : List (Mochi.ChangeId × List Mochi.Flag)) (json : Bool) :
    planKeys cache R rows json = ConflictsStream.plan R rows json :=
  (planKeys_eq cache h I hc rows json).trans (plan_eq R rows json)

#print axioms plan_eq
#print axioms planKeys_eq
#print axioms planKeys_eq_stream
end Mochi.Foot.ConflictsMemo
