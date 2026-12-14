import Mochi.Foot.FlatAdvance

/-! Reuse the compact change metadata when constructing historical flat tables.
The mapped snapshot callback otherwise decodes complete writer objects per key.
The existing key replay shares its metadata and uses the packed op reader. -/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent

@[noinline] def buildFlatTabKeys (cache : KeyCache) (R : Rd) (i : Nat) : TabI :=
  buildFlatTab (snapshotKeysReader cache R) i

theorem buildFlatTabKeys_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (i : Nat) :
    buildFlatTabKeys cache R i = buildFlatTab R i := by
  rw [buildFlatTabKeys, snapshotKeysReader_eq hl I hR cache hc]

@[noinline] def advanceFlatKeys (cache : KeyCache) (R : Rd) (tab : Option TabI) : Option TabI :=
  advanceFlatRd cache (snapshotKeysReader cache R) tab

theorem advanceFlatKeys_eq {R : Rd} {st : FState} {ob lb : ByteArray}
    (hl : FState.loadB ob lb = .ok st) (I : st.Inv) (hR : R.Agrees st)
    (cache : KeyCache) (hc : cache.Valid R) (tab : Option TabI) :
    advanceFlatKeys cache R tab = advanceFlatRd cache R tab := by
  rw [advanceFlatKeys, snapshotKeysReader_eq hl I hR cache hc]

/-- None records a nonlinear history; deleting auxiliary files cannot cause it. -/
theorem headIsOf_none (main : Array ChangeId) (h : main.isEmpty = false)
    (deps : List ChangeId) (i : ChangeId) : headIsOf main none deps i = none := by
  cases deps with
  | nil => simp [headIsOf, h]
  | cons d ds => cases ds <;> rfl

#print axioms buildFlatTabKeys_eq
#print axioms advanceFlatKeys_eq
#print axioms headIsOf_none
end Mochi.Foot
