import MochiMread.SpanCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxHeartbeats 200000

theorem span_row_word_value (value : UInt64) :
    (value.toBitVec &&& 0x3fffffffffffffff#64).toNat=value.toNat%2^62 := by
  simp only [BitVec.toNat_and,UInt64.toNat_toBitVec]
  change value.toNat &&& (2^62-1)=value.toNat%2^62
  exact Nat.and_two_pow_sub_one_eq_mod value.toNat 62

theorem span_high_word_value (value : UInt64) :
    (value.toBitVec >>> 63).toNat=value.toNat/2^63 := by
  simp only [BitVec.toNat_ushiftRight,UInt64.toNat_toBitVec,Nat.shiftRight_eq_div_pow]

theorem span_high_quotient_bound (value : UInt64) : value.toNat/2^63<2 := by
  have bound := value.toBitVec.isLt
  simp only [UInt64.toNat_toBitVec] at bound
  omega

theorem span_high_bool (value : UInt64) :
    (value.toNat/2^63%2==1)=(value.toNat/2^63==1) := by
  rw [Nat.mod_eq_of_lt (span_high_quotient_bound value)]

/-- Every admitted escaped row has both complete words in the mapped bytes. -/
theorem span_cell_windows (size count row : Nat)
    (native : size<2^63) (valid : count≤(size-16)/8) (inside : row<count/2) :
    16+8*(2*row)+8≤size ∧ 16+8*(2*row+1)+8≤size ∧
    2*row+1≤(2^64-1-16)/8 ∧ row<2^59 := by
  omega

/-- The actual doubled row and two LEAs cannot wrap for an admitted mapped row. -/
theorem span_cell_addresses (row : UInt64) (bounded : row.toNat<2^59) :
    (row.toBitVec+row.toBitVec).toNat=2*row.toNat ∧
    ((row.toBitVec+row.toBitVec)*8#64+16#64).toNat=16+8*(2*row.toNat) ∧
    ((row.toBitVec+row.toBitVec)*8#64+24#64).toNat=16+8*(2*row.toNat+1) := by
  have twice : (row.toBitVec+row.toBitVec).toNat=2*row.toNat := by
    rw [BitVec.toNat_add,UInt64.toNat_toBitVec]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨twice,?_,?_⟩
  · simp only [BitVec.toNat_add,BitVec.toNat_mul,twice,
      show (8#64).toNat=8 by rfl,show (16#64).toNat=16 by rfl,
      show (24#64).toNat=24 by rfl]
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [BitVec.toNat_add,BitVec.toNat_mul,twice,
      show (8#64).toNat=8 by rfl,show (16#64).toNat=16 by rfl,
      show (24#64).toNat=24 by rfl]
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_row_word_value
#print axioms Mochi.Machine.Mread.span_high_word_value
#print axioms Mochi.Machine.Mread.span_high_quotient_bound
#print axioms Mochi.Machine.Mread.span_high_bool
#print axioms Mochi.Machine.Mread.span_cell_windows
#print axioms Mochi.Machine.Mread.span_cell_addresses
