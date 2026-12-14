import MochiMread.ReaderEngine

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem rows_fetch_payload {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+13)=some ⟨3,regular .W64 (.mov (reg .rdi .W64)
      (.mem (memory .rdi 0)))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 13 (by decide) (by rfl)

theorem rows_fetch_header_offset {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+16)=some ⟨5,regular .W32 (.mov (reg .rsi .W32) (immediate 8))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 16 (by decide) (by rfl)

theorem rows_fetch_capacity_shift {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+21)=some ⟨4,regular .W64 (.shr (reg .rdx .W64) (.imm8 (.int64 3)))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 21 (by decide) (by rfl)

theorem rows_fetch_capacity_subtract {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+25)=some ⟨4,regular .W64 (.sub (reg .rdx .W64) (immediate 2))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 25 (by decide) (by rfl)

theorem rows_capacity_value (size : UInt64) (long : 16 ≤ size.toNat) :
    (UInt64.ofBitVec (size.toBitVec >>> 3)-2).toNat=(size.toNat-16)/8 := by
  rw [UInt64.toNat_sub]
  simp only [UInt64.toNat_ofBitVec,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    UInt64.toNat_toBitVec,show 2^3=8 by rfl,show (2 : UInt64).toNat=2 by rfl]
  have sizeBound := size.toBitVec.isLt
  simp only [UInt64.toNat_toBitVec] at sizeBound
  omega

theorem rows_fetch_count_compare {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+34)=some ⟨3,regular .W64 (.cmp (reg .rdx .W64) (operand .rax .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 34 (by decide) (by rfl)

theorem rows_fetch_count_branch {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+37)=some ⟨2,.branch (some .c) (base+51)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 37 (by decide)
  change some (⟨2,Kind.branch (some .c) ((base+37)+2+Int64.ofInt 12)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem rows_fetch_high_zero {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+39)=some ⟨2,regular .W32 (.xor (reg .rdx .W32) (operand .rdx .W32))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 39 (by decide) (by rfl)

theorem rows_fetch_quotient_return {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+44)=some ⟨1,regular .W64 .ret⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 44 (by decide) (by rfl)

theorem rows_fetch_call {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+29)=some ⟨5,regular .W64 (.call (.rel (.int64 (-914))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 29 (by decide) (by rfl)

theorem rows_valid_spec (bytes output : ByteArray) (width : Nat)
    (valid : Mochi.Disk.rdU64 bytes 8 ≤ if bytes.size < 16 then 0 else (bytes.size-16)/8) :
    (Mochi.Disk.R2.Read.rows bytes width).run output=
      (Except.ok (Mochi.Disk.rdU64 bytes 8/width),output) := by
  have guard : ¬(if bytes.size < 16 then 0 else (bytes.size-16)/8) < Mochi.Disk.rdU64 bytes 8 := by omega
  simp [Mochi.Disk.R2.Read.rows,guard]
  rfl

theorem rows_fetch_damage_call {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerRowsBytes) :
    fetchFillScalar mem (base+51)=some ⟨5,regular .W64 (.call (.rel (.int64 (-136))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 51 (by decide) (by rfl)

theorem rows_damaged_spec (bytes output : ByteArray) (width : Nat)
    (invalid : (if bytes.size < 16 then 0 else (bytes.size-16)/8) < Mochi.Disk.rdU64 bytes 8) :
    (Mochi.Disk.R2.Read.rows bytes width).run output=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),output) := by
  simp [Mochi.Disk.R2.Read.rows,Mochi.Disk.R2.Read.damaged,invalid]
  rfl

end Mochi.Machine.Mread
