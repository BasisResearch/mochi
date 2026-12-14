import MochiMread.ReaderCellComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith

def readerNeedCountBytes : List UInt8 := [0x48,0x8b,0x57,0x08,0x48,0x83,0xfa,0x0f,0x76,0x1a,0x48,0x8b,0x3f,0xbe,0x08,0,0,0,0x48,0xc1,0xea,0x03,0x48,0x83,0xea,0x02,0xe8,0xa1,0xfc,0xff,0xff,0x48,0x39,0xc2,0x72,0x01,0xc3,0xe8,0xb6,0xff,0xff,0xff]

theorem need_count_fetch_0 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem base=some ⟨4,regular .W64 (.mov (reg .rdx .W64) (.mem (memory .rdi 8)))⟩ := by
  change fetchWith decodeFillScalar mem base=_
  simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem need_count_fetch_4 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem (base+4)=some ⟨4,regular .W64 (.cmp (reg .rdx .W64) (immediate 15))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 4 (by decide) (by rfl)

theorem need_count_fetch_8 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem (base+8)=some ⟨2,.branch (some .be) (base+36)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 8 (by decide)
  change some (⟨2,Kind.branch (some .be) ((base+8)+2+Int64.ofInt 26)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem need_count_fetch_10 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem (base+10)=some ⟨3,regular .W64 (.mov (reg .rdi .W64) (.mem (memory .rdi 0)))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 10 (by decide) (by rfl)

theorem need_count_fetch_13 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem (base+13)=some ⟨5,regular .W32 (.mov (reg .rsi .W32) (immediate 8))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 13 (by decide) (by rfl)

theorem need_count_fetch_18 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem (base+18)=some ⟨4,regular .W64 (.shr (reg .rdx .W64) (.imm8 (.int64 3)))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 18 (by decide) (by rfl)

theorem need_count_fetch_22 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem (base+22)=some ⟨4,regular .W64 (.sub (reg .rdx .W64) (immediate 2))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 22 (by decide) (by rfl)

theorem need_count_fetch_26 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem (base+26)=some ⟨5,regular .W64 (.call (.rel (.int64 (-863))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 26 (by decide) (by rfl)

theorem need_count_fetch_31 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem (base+31)=some ⟨3,regular .W64 (.cmp (reg .rdx .W64) (operand .rax .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 31 (by decide) (by rfl)

theorem need_count_fetch_34 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem (base+34)=some ⟨2,.branch (some .c) (base+37)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 34 (by decide)
  change some (⟨2,Kind.branch (some .c) ((base+34)+2+Int64.ofInt 1)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem need_count_fetch_36 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem (base+36)=some ⟨1,regular .W64 .ret⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 36 (by decide) (by rfl)

theorem need_count_fetch_37 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerNeedCountBytes) :
    fetchFillScalar mem (base+37)=some ⟨5,regular .W64 (.call (.rel (.int64 (-74))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 37 (by decide) (by rfl)

end Mochi.Machine.Mread
