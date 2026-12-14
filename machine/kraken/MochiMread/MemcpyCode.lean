import MochiMmap.MemcpyRuntime
import MochiMmap.SliceCopyMemory
import MochiMmap.Fetch
import MochiMmap.U8At

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith

/-- The captured static reader copy loop and all twelve real instruction fetches. -/
def readerMemcpyBytes : List UInt8 :=
  [0xf3, 0xf, 0x1e, 0xfa, 0x48, 0x85, 0xd2, 0x74, 0x17, 0x31, 0xc0, 0xf, 0x1f, 0x44, 0x0, 0x0,
   0xf, 0xb6, 0xc, 0x6, 0x88, 0xc, 0x7, 0x48, 0x83, 0xc0, 0x1, 0x48, 0x39, 0xc2, 0x75, 0xf0,
   0x48, 0x89, 0xf8, 0xc3]

theorem reader_memcpy_fetch_0 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+.ofNat 0)=some ⟨4,.endbr64⟩ := by
  exact fetch_of_loaded_at code 0 (by decide) (by rfl)

theorem reader_memcpy_fetch_4 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+.ofNat 4)=some ⟨3,regular .W64 (.test (reg .rdx .W64) (operand .rdx .W64))⟩ := by
  exact fetch_of_loaded_at code 4 (by decide) (by rfl)

theorem reader_memcpy_fetch_9 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+.ofNat 9)=some ⟨2,regular .W32 (.xor (reg .rax .W32) (operand .rax .W32))⟩ := by
  exact fetch_of_loaded_at code 9 (by decide) (by rfl)

theorem reader_memcpy_fetch_11 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+.ofNat 11)=some ⟨5,regular .W32 (.nop 5)⟩ := by
  exact fetch_of_loaded_at code 11 (by decide) (by rfl)

theorem reader_memcpy_fetch_16 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+.ofNat 16)=some ⟨4,regular .W32 (.movzx (w' := .W8) (reg .rcx .W32) (.mem (indexed .rsi .rax 0)))⟩ := by
  exact fetch_of_loaded_at code 16 (by decide) (by rfl)

theorem reader_memcpy_fetch_20 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+.ofNat 20)=some ⟨3,regular .W8 (.mov (.mem (indexed .rdi .rax 0)) (operand .rcx .W8))⟩ := by
  exact fetch_of_loaded_at code 20 (by decide) (by rfl)

theorem reader_memcpy_fetch_23 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+.ofNat 23)=some ⟨4,regular .W64 (.add (reg .rax .W64) (immediate 1))⟩ := by
  exact fetch_of_loaded_at code 23 (by decide) (by rfl)

theorem reader_memcpy_fetch_27 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+.ofNat 27)=some ⟨3,regular .W64 (.cmp (reg .rdx .W64) (operand .rax .W64))⟩ := by
  exact fetch_of_loaded_at code 27 (by decide) (by rfl)

theorem reader_memcpy_fetch_32 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+.ofNat 32)=some ⟨3,regular .W64 (.mov (reg .rax .W64) (operand .rdi .W64))⟩ := by
  exact fetch_of_loaded_at code 32 (by decide) (by rfl)

theorem reader_memcpy_fetch_35 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+.ofNat 35)=some ⟨1,regular .W64 .ret⟩ := by
  exact fetch_of_loaded_at code 35 (by decide) (by rfl)

theorem reader_memcpy_fetch_7 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+7)=some ⟨2,.branch (some .z) (base+32)⟩ := by
  apply fetch_of_loaded_at code 7 (by decide)
  change some (⟨2,Kind.branch (some .z) ((base+7)+2+Int64.ofInt (23))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memcpy_fetch_30 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetch mem (base+30)=some ⟨2,.branch (some .nz) (base+16)⟩ := by
  apply fetch_of_loaded_at code 30 (by decide)
  change some (⟨2,Kind.branch (some .nz) ((base+30)+2+Int64.ofInt (-16))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

end Mochi.Machine.Mread
