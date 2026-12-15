import MochiMread.PutSliceCode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem put_slice_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+0)=some ⟨2,regular .W64 (.push (Operand.reg (.low .r13 .W64)))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 0 (by decide) (by rfl)

theorem put_slice_fetch_2 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+2)=some ⟨2,regular .W64 (.push (Operand.reg (.low .r12 .W64)))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 2 (by decide) (by rfl)

theorem put_slice_fetch_4 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+4)=some ⟨1,regular .W64 (.push (Operand.reg (.low .rbp .W64)))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 4 (by decide) (by rfl)

theorem put_slice_fetch_5 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+5)=some ⟨1,regular .W64 (.push (Operand.reg (.low .rbx .W64)))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 5 (by decide) (by rfl)

theorem put_slice_fetch_6 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+6)=some ⟨3,regular .W64 (.cmp (reg .rsi .W64) (reg .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 6 (by decide) (by rfl)

theorem put_slice_fetch_15 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+15)=some ⟨3,regular .W64 (.sub (reg .rsi .W64) (reg .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 15 (by decide) (by rfl)

theorem put_slice_fetch_18 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+18)=some ⟨3,regular .W64 (.mov (reg .r9 .W64) (reg .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 18 (by decide) (by rfl)

theorem put_slice_fetch_21 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+21)=some ⟨3,regular .W64 (.cmp (reg .rsi .W64) (reg .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 21 (by decide) (by rfl)

theorem put_slice_fetch_9 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+9)=some ⟨6,Kind.branch (some .b) (base+832)⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 9 (by decide)
  change some (⟨6,Kind.branch (some .b) ((base+9)+6+Int64.ofInt 817)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_fetch_24 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+24)=some ⟨6,Kind.branch (some .b) (base+832)⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 24 (by decide)
  change some (⟨6,Kind.branch (some .b) ((base+24)+6+Int64.ofInt 802)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_fetch_832 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+832)=some
      ⟨5,regular .W64 (.call (.rel (.int64 (-1941))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 832 (by decide) (by rfl)

end Mochi.Machine.Mread
