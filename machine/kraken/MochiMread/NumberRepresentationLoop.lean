import MochiMread.NumberRepresentationSize

namespace Mochi.Machine.Mread
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- Every original Lean decimal representation occupies at least one scratch byte. -/
theorem number_repr_positive (value : Nat) : 0 < (toString value).toUTF8.size := by
  rw [number_repr_size]
  exact Nat.length_toDigits_pos

/-- The terminal iteration stores the only byte of the original small decimal representation. -/
theorem number_small_reverse (value : Nat) (small : value < 10) :
    (toString value).toUTF8.toList.reverse=[(value%10+48).toUInt8] := by
  rw [number_small_repr value small,Nat.mod_eq_of_lt small]
  simp [Mochi.Impl.BA.toList_eq]

/-- The native forward scratch sequence is the reverse of the unchanged decimal representation. -/
theorem number_large_reverse (value : Nat) (continued : 10 ≤ value) :
    (toString value).toUTF8.toList.reverse=
      (value%10+48).toUInt8::(toString (value/10)).toUTF8.toList.reverse := by
  rw [number_large_repr value continued,Mochi.Impl.BA.toList_append,List.reverse_append]
  simp [Mochi.Impl.BA.toList_eq]

/-- Removing one generated digit decreases the exact remaining byte count. -/
theorem number_large_size (value : Nat) (continued : 10 ≤ value) :
    (toString value).toUTF8.size=(toString (value/10)).toUTF8.size+1 := by
  rw [number_large_repr value continued,ByteArray.size_append]
  rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_repr_positive
#print axioms Mochi.Machine.Mread.number_small_reverse
#print axioms Mochi.Machine.Mread.number_large_reverse
#print axioms Mochi.Machine.Mread.number_large_size
