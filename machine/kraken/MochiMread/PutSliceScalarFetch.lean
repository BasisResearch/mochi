import MochiMread.PutSlicePush

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem put_slice_scalar_fetch_6 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+6)=some ⟨3,regular .W64 (.cmp (reg .rsi .W64) (reg .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 6 (by decide) (by rfl)

theorem put_slice_scalar_fetch_15 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+15)=some ⟨3,regular .W64 (.sub (reg .rsi .W64) (reg .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 15 (by decide) (by rfl)

theorem put_slice_scalar_fetch_18 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+18)=some ⟨3,regular .W64 (.mov (reg .r9 .W64) (reg .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 18 (by decide) (by rfl)

theorem put_slice_scalar_fetch_21 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+21)=some ⟨3,regular .W64 (.cmp (reg .rsi .W64) (reg .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 21 (by decide) (by rfl)

theorem put_slice_scalar_fetch_9 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+9)=some ⟨6,Kind.branch (some .b) (base+832)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 9 (by decide)
  change some (⟨6,Kind.branch (some .b) ((base+9)+6+Int64.ofInt 817)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_scalar_fetch_24 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+24)=some ⟨6,Kind.branch (some .b) (base+832)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 24 (by decide)
  change some (⟨6,Kind.branch (some .b) ((base+24)+6+Int64.ofInt 802)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_scalar_fetch_832 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+832)=some
      ⟨5,regular .W64 (.call (.rel (.int64 (-1941))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 832 (by decide) (by rfl)

end Mochi.Machine.Mread
