import MochiMread.NumberDigitValues

namespace Mochi.Machine.Mread

/-- Decimal UTF-8 output has exactly one byte for each original Lean digit character. -/
theorem number_repr_size (value : Nat) :
    (toString value).toUTF8.size=(Nat.toDigits 10 value).length := by
  induction value using Nat.strongRecOn with
  | ind value induction =>
    by_cases short : value < 10
    · rw [number_small_repr value short,Nat.toDigits_of_lt_base short]
      rfl
    · have continued : 10 ≤ value := by omega
      have smaller : value/10 < value := (number_quotient_progress value continued).2
      rw [number_large_repr value continued,ByteArray.size_append,induction (value/10) smaller,
        Nat.toDigits_of_base_le (by decide) continued,List.length_append,List.length_singleton]
      rfl

/-- The actual twenty-byte array holds every possible native integer representation. -/
theorem number_native_repr_size (value : UInt64) : (toString value.toNat).toUTF8.size ≤ 20 := by
  rw [number_repr_size]
  exact number_digits_bound value

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.number_repr_size
#print axioms Mochi.Machine.Mread.number_native_repr_size
