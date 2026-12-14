import Mochi.Remote.ReplanViews
import Mochi.Remote.WireB

/-! Changing the transport's sampling/poll cadence can change read boundaries,
not the bytes written by its existing trusted pipe. These are decoder-boundary
lemmas, not a verification of the C shim or its resource-cap implementation. -/
namespace Mochi.Remote.ChildChunks
open Mochi.Impl

theorem append_toList (chunks : List ByteArray) (acc : ByteArray) :
    (chunks.foldl (· ++ ·) acc).toList =
      acc.toList ++ chunks.flatMap ByteArray.toList := by
  induction chunks generalizing acc with
  | nil => simp
  | cons b bs ih => simp [List.foldl_cons, ih, List.append_assoc]

theorem decodePlan_chunks (chunks : List ByteArray) :
    decodePlan (chunks.foldl (· ++ ·) ByteArray.empty).toList =
      decodePlan (chunks.flatMap ByteArray.toList) := by
  simp [append_toList]

theorem decodePlan_partition (chunks : List ByteArray) (p : Plan)
    (h : chunks.flatMap ByteArray.toList = encodePlan p) :
    decodePlan (chunks.foldl (· ++ ·) ByteArray.empty).toList = some p := by
  rw [decodePlan_chunks, h, decodePlan_encodePlan]

theorem decodePacket_chunks (old : ReplanViews.Memo) (ctx : List (Array Mochi.Tree.Op))
    (chunks : List ByteArray) :
    ReplanViews.decode old ctx (chunks.foldl (· ++ ·) ByteArray.empty).toList =
      ReplanViews.decode old ctx (chunks.flatMap ByteArray.toList) := by
  simp [append_toList]

theorem decodePacket_partition (old m : ReplanViews.Memo) (ctx : List (Array Mochi.Tree.Op))
    (chunks : List ByteArray) (p : Plan)
    (h : chunks.flatMap ByteArray.toList = ReplanViews.encode old ctx (p, m)) :
    ReplanViews.decode old ctx (chunks.foldl (· ++ ·) ByteArray.empty).toList =
      some (p, ReplanViews.restored old ctx m) := by
  rw [decodePacket_chunks, h, ReplanViews.packet_roundtrip]

#print axioms append_toList
#print axioms decodePlan_chunks
#print axioms decodePlan_partition
#print axioms decodePacket_chunks
#print axioms decodePacket_partition
end Mochi.Remote.ChildChunks
