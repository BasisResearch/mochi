import Mochi.Impl.Fast.LoadB

namespace Mochi.Impl.Fast
open Mochi.Impl

/-- Compare encoded chunks one at a time, without concatenating them. -/
def chunksEqual {α : Type} (arr : ByteArray) (enc : α → ByteArray) : Nat → List α → Bool
  | pos, [] => pos == arr.size
  | pos, x::xs =>
    let part := enc x
    eqB (arr.extract pos (pos+part.size)) part && chunksEqual arr enc (pos+part.size) xs

/-- The chunked comparison checks exactly the remaining byte sequence. -/
theorem chunksEqual_eq {α : Type} (arr : ByteArray) (enc : α → ByteArray)
    (xs : List α) (pos : Nat) :
    chunksEqual arr enc pos xs = decide
      (pos ≤ arr.size ∧ arr.toList.drop pos = xs.flatMap (fun x => (enc x).toList)) := by
  apply Bool.eq_iff_iff.2
  induction xs generalizing pos with
  | nil =>
    simp only [chunksEqual,beq_iff_eq,decide_eq_true_eq,List.flatMap_nil,List.drop_eq_nil_iff,
      BA.length_toList]
    omega
  | cons x xs ih =>
    simp only [chunksEqual,Bool.and_eq_true,eqB_iff,ih,decide_eq_true_eq,
      List.flatMap_cons,BA.toList_extract,Nat.add_sub_cancel_left]
    constructor
    · rintro ⟨hp,hbound,htail⟩
      refine ⟨by omega,?_⟩
      have he := List.take_append_drop (enc x).size (arr.toList.drop pos)
      rw [hp,List.drop_drop] at he
      rw [htail] at he
      exact he.symm
    · rintro ⟨hbound,hbytes⟩
      have hn : (enc x).size ≤ arr.size-pos := by
        have he := congrArg List.length hbytes
        simp only [List.length_drop,BA.length_toList,List.length_append] at he
        omega
      refine ⟨?_,by omega,?_⟩
      · rw [hbytes,← BA.length_toList (enc x),List.take_append_length]
      · have he := congrArg (List.drop (enc x).size) hbytes
        simp only [List.drop_drop,← BA.length_toList (enc x),List.drop_append_length] at he
        simpa only [BA.length_toList,Nat.add_comm] using he

/-- Each frame is checked against its own original slice. -/
def validBParts (arr : ByteArray) : Bool :=
  chunksEqual arr (fun part => framesB [part]) 0 (readFramesB arr 0).1

theorem frameChunks_eq (xs : List ByteArray) :
    xs.flatMap (fun part => (framesB [part]).toList) = (framesB xs).toList := by
  simp only [framesB_toList,frames,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.flatMap_map]

/-- Preserve the exact canonical-frame check, including truncated and
noncanonical inputs. This avoids the concatenated encoded-file allocation. -/
@[csimp] theorem validB_eq_parts : @validB = @validBParts := by
  funext arr
  apply Bool.eq_iff_iff.2
  unfold validB validBParts
  rw [eqB_iff,chunksEqual_eq]
  simp only [decide_eq_true_eq,Nat.zero_le,List.drop_zero,true_and,frameChunks_eq]
  constructor <;> intro h <;> exact h.symm

#print axioms validB_eq_parts
end Mochi.Impl.Fast
