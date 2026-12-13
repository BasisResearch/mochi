import MochiMmap.HeaderCopyAll
import MochiMmap.MapHeaderPrepare

namespace Mochi.Machine.Mmap

/-- The copied header and retained mapping bytes establish the existing
accessor representation once the external object's two fields are installed. -/
theorem header_snapshot_mapMemory (owned : BitVec 64 → Prop) (before after : MachineData)
    (object : UInt64) (byte : Nat → UInt8)
    (hcopy : HeaderCopyResult owned
      {before with regs := {before.regs with r12 := minWord before.regs.r12 16}} byte after)
    (hPointer : Mem.loadInt after.dmem before.regs.r13.toBitVec 8 = some (before.regs.rax.toNat : Int))
    (hSize : Mem.loadInt after.dmem (before.regs.r13.toBitVec+8#64) 8 = some (before.regs.r12.toNat : Int))
    (hObjectTag : Mem.loadInt after.dmem (object.toBitVec+7#64) 1 = some 254)
    (hObjectMap : Mem.loadInt after.dmem (object.toBitVec+16#64) 8 = some (before.regs.r13.toNat : Int))
    (hSourceOwned : ∀ i, i < before.regs.r12.toNat → owned (before.regs.rax.toBitVec+BitVec.ofNat 64 i))
    (hRead : ∀ i, i < before.regs.r12.toNat → Mem.loadInt before.dmem
      (before.regs.rax.toBitVec+BitVec.ofNat 64 i) 1 = some ((byte i).toNat : Int)) :
    MapMemory after.dmem object before.regs.r13 before.regs.rax before.regs.r12 (fun i => byte i.toNat) := by
  refine ⟨hObjectTag,hObjectMap,hSize,hPointer,?_,?_⟩
  · intro i hi h16
    change Mem.loadInt after.dmem (before.regs.r13.toBitVec+i+16#64) 1 = some ((byte i.toNat).toNat : Int)
    have hmin : i.toNat < (minWord before.regs.r12 16).toNat := by
      rw [minWord_toNat]
      change i.toNat < min before.regs.r12.toNat 16
      omega
    have h := hcopy.bytes i.toNat hmin
    change Mem.loadInt after.dmem ((before.regs.r13.toBitVec+16#64)+BitVec.ofNat 64 i.toNat) 1 = _ at h
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc,
      BitVec.add_comm 16#64 i,Option.bind_some,Option.pure_def] using h
  · intro i hi _
    change Mem.loadInt after.dmem (before.regs.rax.toBitVec+i) 1 = some ((byte i.toNat).toNat : Int)
    have hkeep := loadInt_frame (before.regs.rax.toBitVec+BitVec.ofNat 64 i.toNat) 1 hcopy.memory (by
      intro j hj
      have hj0 : j=0 := by omega
      subst j
      simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using hSourceOwned i.toNat hi)
    have h := hkeep.trans (hRead i.toNat hi)
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq,Option.bind_some,Option.pure_def] using h

end Mochi.Machine.Mmap
