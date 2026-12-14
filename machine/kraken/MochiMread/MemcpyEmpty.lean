import MochiMread.MemcpyCode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith

/-- The zero-length branch returns the destination and retains selected memory. -/
theorem reader_memcpy_empty_returns (owned : BitVec 64 → Prop) (source : Nat → UInt8)
    (d : MachineData) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec readerMemcpyBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,32,35] → base+.ofNat offset ≠ stop)
    (empty : d.regs.rdx=0)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (MemcpyReturn owned d source) 5 ⟨d,base⟩ := by
  refine returns_step (by simpa using outside 0 (by decide))
    (by simpa using reader_memcpy_fetch_0 base code) ?_
  simp_mmap_at
  refine returns_step (outside 4 (by decide)) (reader_memcpy_fetch_4 base code) ?_
  simp_mmap_at
  simp only [empty]
  intro auxiliaryFlag
  refine returns_step (outside 7 (by decide)) (reader_memcpy_fetch_7 base code) ?_
  simp_mmap_at
  refine returns_step (outside 32 (by decide)) (reader_memcpy_fetch_32 base code) ?_
  simp_mmap_at
  refine returns_step (outside 35 (by decide)) (reader_memcpy_fetch_35 base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,returns]
  refine ⟨rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro index member
    simp only [empty,show (0 : UInt64).toNat=0 by rfl] at member
    omega
  · intro address member
    rfl

end Mochi.Machine.Mread
