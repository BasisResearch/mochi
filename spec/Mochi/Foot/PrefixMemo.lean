import Mochi.Foot.LandTreeMemo
import Mochi.Foot.SnapshotJoinMemo
import Mochi.Foot.FlatPacketRefs
import Mochi.Foot.PrefixQuery

/-! Positive one-parent prefixes retain the existing cheap delta. Missing
or negative rows use the shared snapshot reader for their required rebuild. -/
namespace Mochi.Foot.PrefixMemo
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

def build (cache : KeyCache) (R : Rd) (old : Option FlatBootReuse.SavedRows) (c : Nat) : FlatBootReuse.SavedRows :=
  PrefixQuery.build cache R old c

theorem build_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old c) :
    build cache R old c = FlatBootReuse.build cache R old c := by
  exact PrefixQuery.build_eq hl I hR cache hc old c

def advance (cache : KeyCache) (R : Rd) (old : Option FlatBootReuse.SavedRows) :
    Option FlatBootReuse.SavedRows :=
  if (flatParent cache R).isSome &&
      (old.map fun r => r.2.all fun row => row.2.2.isSome).getD false then
    FlatBootReuse.advance cache R old else
  match R.main.back? with
  | none => none
  | some c => match old with
    | some r => if r.1 == c then some r else some (build cache R old c)
    | none => some (build cache R none c)

theorem advance_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old) :
    advance cache R old = FlatBootReuse.advance cache R old := by
  simp only [advance,build_eq hl I hR cache hc]
  split
  · rfl
  · rfl

@[noinline] def produce (cache : KeyCache) (R : Rd) (old : Option FlatBootReuse.SavedRows)
    (_ : Unit) : ByteArray := FlatPacketRefs.encode old (advance cache R old)

theorem produce_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (old u) :
    produce cache R old u = FlatPacketRefs.produce cache R old u := by
  simp only [produce,FlatPacketRefs.produce,advance_eq hl I hR cache hc]

#print axioms build_eq
#print axioms advance_eq
#print axioms produce_eq
end Mochi.Foot.PrefixMemo
