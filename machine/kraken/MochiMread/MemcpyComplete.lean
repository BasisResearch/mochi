import MochiMread.MemcpyNonempty

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith

/-- Every machine-word length satisfies the existing byte-copy and System V result contract. -/
theorem reader_memcpy_returns (owned : BitVec 64 → Prop) (source : Nat → UInt8)
    (d : MachineData) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec readerMemcpyBytes)
    (codeOwned : ∀ offset, offset < readerMemcpyBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (sourceOwned : ∀ offset, offset < d.regs.rdx.toNat → owned (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < d.regs.rdx.toNat →
      address ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,9,11,16,20,23,27,30,32,35] → base+.ofNat offset ≠ stop)
    (readable : ∀ offset, offset < d.regs.rdx.toNat → Mem.loadInt d.dmem
      (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int))
    (writable : ∀ offset, offset < d.regs.rdx.toNat → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (MemcpyReturn owned d source) (5*d.regs.rdx.toNat+7) ⟨d,base⟩ := by
  by_cases empty : d.regs.rdx=0
  · have completed := reader_memcpy_empty_returns owned source d base stop code (by
      intro offset member
      apply outside offset
      simp at member ⊢
      omega) empty returnWord
    have execution : returnsWith fetch stop (MemcpyReturn owned d source) 5 ⟨d,base⟩ := by
      simpa only [returnsWith_base] using completed
    simpa only [returnsWith_base] using
      returnsWith_fuel_mono (m := 5*d.regs.rdx.toNat+7) (by omega) execution
  · exact reader_memcpy_nonempty_returns owned source d base stop code codeOwned sourceOwned stackOwned
      disjoint outside empty readable writable returnWord

end Mochi.Machine.Mread
