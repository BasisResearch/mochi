import MochiMmap.SavedStack
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The four register saves leave the subsequent CALL slot unchanged. -/
theorem slice_saved_call_slot (d : MachineData) :
    Mem.loadInt (sliceSavedData d).dmem (d.regs.rsp.toBitVec-64#64) 8 =
      Mem.loadInt d.dmem (d.regs.rsp.toBitVec-64#64) 8 := by
  let sp := d.regs.rsp.toBitVec
  let m1 := Mem.storeInt d.dmem (sp-8#64) 8 d.regs.r13.toBitVec.toInt
  let m2 := Mem.storeInt m1 (sp-16#64) 8 d.regs.r12.toBitVec.toInt
  let m3 := Mem.storeInt m2 (sp-24#64) 8 d.regs.rbp.toBitVec.toInt
  let m4 := Mem.storeInt m3 (sp-32#64) 8 d.regs.rbx.toBitVec.toInt
  have hmem : (sliceSavedData d).dmem = m4 := by
    simp [sliceSavedData,pushedData,Reg64s.set64,Reg64s.get64,BitVec.sub_sub,m1,m2,m3,m4,sp]
  rw [hmem]
  change Mem.loadInt m4 (sp-64#64) 8 = _
  dsimp only [m4]
  rw [stack_store_other m3 sp 32 64 d.regs.rbx.toBitVec.toInt (by decide) (by decide) (by decide)]
  dsimp only [m3]
  rw [stack_store_other m2 sp 24 64 d.regs.rbp.toBitVec.toInt (by decide) (by decide) (by decide)]
  dsimp only [m2]
  rw [stack_store_other m1 sp 16 64 d.regs.r12.toBitVec.toInt (by decide) (by decide) (by decide)]
  dsimp only [m1]
  rw [stack_store_other d.dmem sp 8 64 d.regs.r13.toBitVec.toInt (by decide) (by decide) (by decide)]

theorem slice_saved_call_rsp (d : MachineData) (ret : Int64) :
    (nearCallData (sliceSavedData d) ret).regs.rsp = d.regs.rsp-64 := by
  apply UInt64.toBitVec_inj.mp
  simp [nearCallData,eqCallData,sliceSavedData,pushedData,Reg64s.set64,Reg64s.get64,BitVec.sub_sub]

theorem stack_align_sub64 (sp : UInt64) : (sp-64).toNat % 16 = sp.toNat % 16 := by
  rw [UInt64.toNat_sub]
  change ((2^64-64+sp.toNat) % 2^64) % 16 = _
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  simp [Nat.add_mod]

end Mochi.Machine.Mmap
