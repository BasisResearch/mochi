import MochiMmap.HeaderVexResources
import MochiMmap.MapHeaderIOSuccess

namespace Mochi.Machine.Mmap

/-- Physical pointer storage and copy/native resources after the emitted count preparation. -/
structure HeaderPrepareRuntimeResources
    (owned : BitVec 64 → Prop) (fsBase : BitVec 64) (d caller : MachineData)
    (classPointer mapped size : UInt64) (byte : Nat → UInt8) (pc classSlot stop : Int64) where
  oldWord : Int
  codeOwned : ∀ i, i < 16 → owned (pc.toBitVec+BitVec.ofNat 64 i)
  separate : ∀ p, owned p → ∀ i, i < 8 → p ≠ d.regs.r13.toBitVec+BitVec.ofNat 64 i
  slot : Mem.loadInt d.dmem d.regs.r13.toBitVec 8=some oldWord
  contexts : ∀ e : MachineData,
    e.regs={d.regs with rdx := 16,r12 := minWord d.regs.r12 16} →
    e.dmem=Mem.storeInt d.dmem d.regs.r13.toBitVec 8 d.regs.rax.toBitVec.toInt →
    e.zmms=d.zmms → (∀ p, owned p → e.dmem.get? p=d.dmem.get? p) →
    Mem.loadInt e.dmem d.regs.r13.toBitVec 8=some (d.regs.rax.toNat : Int) →
    HeaderVexRuntimeResources
      (fun p => owned p ∨ ∃ i, i < 8 ∧ p=d.regs.r13.toBitVec+BitVec.ofNat 64 i)
      fsBase e caller classPointer mapped size byte (pc+16) classSlot stop

end Mochi.Machine.Mmap
