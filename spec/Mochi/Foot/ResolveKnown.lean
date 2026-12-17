import Mochi.Foot.ResolveStreamItems
import Mochi.Foot.ConflictsMeta

/-! Validation needs item existence, rather than its full rendered context.
Compact metadata certifies named landing rows; all other IDs retain the
original item validation, including its first unknown-ID error. -/
namespace Mochi.Foot.ResolveKnown
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast Mochi.Impl.Agent Mochi.Remote Mochi.Forge

def known (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag)) (ids : List String) : Bool :=
  ids.all fun id => rows.any fun (i,_) =>
    s!"L{i}" == id && (readKeysCache R.obj cache i).isSome

theorem known_eq (cache : KeyCache) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R) (rows ids) :
    known cache R rows ids = idsKnownL rows (Mochi.Forge.Thin.storeOfT st) ids := by
  have hi (i : Nat) : (readKeysCache R.obj cache i).isSome =
      ((Mochi.Forge.Thin.storeOfT st).find? (·.id == i)).isSome := by
    rw [KeyCache.read_eq cache R hc]
    have he := congrArg Option.isSome (ConflictsMeta.lookup_eq hR I i)
    simpa only [ConflictsMeta.lookup,ReplyRd.findScan_eq,ReplyRd.store_eq hR,
      Option.isSome_map] using he
  simp only [known,idsKnownL,hi]

def validate {α : Type} (cache : KeyCache) (R : Rd) (rows : List (ChangeId × List Flag))
    (ids : List String) (items : Unit → Except String (List Item))
    (fail : String → α) (next : Unit → α) : α :=
  if known cache R rows ids then next () else ResolveContext.validate ids (items ()) fail next

theorem validate_eq {α : Type} (cache : KeyCache) {R : Rd} {st : FState}
    (I : st.Inv) (hR : R.Agrees st) (hc : cache.Valid R) (rows ids)
    (items : Unit → Except String (List Item))
    (he : items () = ResolveStreamItems.selected ids R rows)
    (fail : String → α) (next : Unit → α) :
    validate cache R rows ids items fail next = ResolveContext.validate ids (items ()) fail next := by
  unfold validate
  split
  · next hk =>
    rw [known_eq cache I hR hc] at hk
    obtain ⟨its,hit,hknown⟩ := itemsC_known hk
    rw [he,ResolveStreamItems.selected_eq,ResolveStreamItems.items_eq,
      ResolveSelected.items_eq,readItems_eq hR I,hit]
    simp only [Except.map,ResolveContext.validate,ResolveContext.find_unknown_filter,hknown]
  · rfl

#print axioms known_eq
#print axioms validate_eq
end Mochi.Foot.ResolveKnown
