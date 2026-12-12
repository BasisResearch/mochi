import Mochi.Foot.Iface
import Mochi.Impl.Fast.Proof.CliIOF

/-!
# The object inventory needed by the footprint builder

`Rd.hasObj` is a membership oracle, not an enumeration. The log is not a
complete inventory: a valid store can contain an object that has never been
submitted. This module records that case without changing the interface.
-/
namespace Mochi.Foot
open Mochi Mochi.Impl Mochi.Impl.Cli Mochi.Impl.Fast

/-- An object frame with no corresponding log record. -/
def orphanState (b : Bytes) : FState :=
  { (default : FState) with objs := ⟨[(objHash b, b.toByteArray)]⟩ }

/-- Loading accepts an unreferenced object, even with an empty log. -/
theorem load_orphan (b : Bytes) :
    FState.loadB (frame b).toByteArray ByteArray.empty = .ok (orphanState b) := by
  rw [loadB_eq]
  simp only [BA.toList_toByteArray]
  have he : ByteArray.empty.toList = [] := by rw [BA.toList_eq]; rfl
  rw [he]
  have hf : readFrames [] = ([], []) := readFrames_none rfl
  have hr : readRecords Codec.bytes [] = (some [], true) := by
    simp [readRecords, hf]
  have hp : FObjs.put b {} = some (objHash b, ⟨[(objHash b, b.toByteArray)]⟩) := by
    simp [FObjs.put, FObjs.get, List.lookup]
  unfold FState.load
  rw [readFrames_frame, hr]
  simp only [List.isEmpty_nil, ↓reduceIte,
    List.foldlM_cons, List.foldlM_nil, hp, Option.map_some]
  rfl

/-- The store invariant also accepts this state. -/
theorem orphan_inv (b : Bytes) : (orphanState b).Inv :=
  FState.inv_empty.with_ol _ []

/-- The object is visible to the reads, despite the empty log and store order. -/
theorem orphan_reads (b : Bytes) :
    (Rd.ofState (orphanState b)).hasObj (objHash b) = true ∧
    (Rd.ofState (orphanState b)).log = [] ∧
    (Rd.ofState (orphanState b)).storeOrder = #[] := by
  refine ⟨?_, rfl, rfl⟩
  simp [Rd.ofState, orphanState, List.lookup]

/-- Empty objects cannot meet the footprint contract, for any requested need. -/
theorem orphan_not_empty_objs (b : Bytes) (F : FState) (N : Need)
    (hF : F.objs.objs = []) : ¬ FootOK2 F (orphanState b) N := by
  intro h
  have e := h.objs (objHash b)
  simp [hF, orphanState] at e

end Mochi.Foot
