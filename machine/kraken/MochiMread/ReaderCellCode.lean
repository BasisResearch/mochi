import MochiMread.ReaderComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith

theorem reader_cell_scalar_fetch_0 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetchFillScalar mem (base+.ofNat 0)=some ⟨4,regular .W64 (.mov (reg .rax .W64) (.mem (memory .rdi 8)))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem reader_cell_scalar_fetch_4 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetchFillScalar mem (base+.ofNat 4)=some ⟨4,regular .W64 (.cmp (reg .rax .W64) (immediate 7))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 4 (by decide) (by rfl)

theorem reader_cell_scalar_fetch_32 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetchFillScalar mem (base+.ofNat 32)=some ⟨2,regular .W32 (.xor (reg .rax .W32) (operand .rax .W32))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 32 (by decide) (by rfl)

theorem reader_cell_scalar_fetch_34 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetchFillScalar mem (base+.ofNat 34)=some ⟨1,regular .W64 .ret⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 34 (by decide) (by rfl)

theorem reader_cell_scalar_fetch_8 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetchFillScalar mem (base+8)=some ⟨2,.branch (some .be) (base+32)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 8 (by decide)
  change some (⟨2,Kind.branch (some .be) ((base+8)+2+22)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_cell_scalar_fetch_10 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetchFillScalar mem (base+10)=some ⟨8,regular .W64 (.lea (.low .rsi .W64)
      {base := none,idx := some ⟨.rsi,.W64⟩,disp := .int64 16})⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 10 (by decide) (by rfl)

theorem reader_cell_scalar_fetch_18 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetchFillScalar mem (base+18)=some ⟨4,regular .W64 (.sub (reg .rax .W64) (immediate 8))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 18 (by decide) (by rfl)

theorem reader_cell_scalar_fetch_22 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetchFillScalar mem (base+22)=some ⟨3,regular .W64 (.cmp (reg .rax .W64) (operand .rsi .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 22 (by decide) (by rfl)

theorem reader_cell_scalar_fetch_25 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetchFillScalar mem (base+25)=some ⟨2,.branch (some .c) (base+32)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 25 (by decide)
  change some (⟨2,Kind.branch (some .c) ((base+25)+2+5)⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_cell_scalar_fetch_27 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetchFillScalar mem (base+27)=some ⟨3,regular .W64 (.mov (reg .rdi .W64) (.mem (memory .rdi 0)))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 27 (by decide) (by rfl)

theorem reader_cell_scalar_fetch_30 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec cellPartBytes) :
    fetchFillScalar mem (base+30)=some ⟨2,.branch none (base+Int64.ofInt (-16))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 30 (by decide)
  change some (⟨2,Kind.branch none ((base+30)+2+Int64.ofInt (-48))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

end Mochi.Machine.Mread
