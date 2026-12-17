import MochiMread.TextDamageCall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

structure TextDamageResources (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (pending : ByteArray) : Prop where
  code : BytesAt data.dmem base.toBitVec readerPutTextBytes
  slot : ∃ old, Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old
  handler : DamagedInitialResources owned (spanDamageProjection data) (base+Int64.ofInt (-2672)) pending
  separate : ∀ address, DamagedInitialRead owned (spanDamageProjection data)
      (base+Int64.ofInt (-2672)) address → ∀ index, index<8 →
        address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index

theorem text_damage_target_distinct (base : Int64) :
    ∀ offset : Nat, offset∈[62,69,72,78,82,85,88,442] →
      base+Int64.ofNat offset≠base+Int64.ofInt (-2672) := by
  intro offset listed same
  have unequal : (Int64.ofNat offset).toBitVec≠(Int64.ofInt (-2672)).toBitVec := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  apply unequal
  apply (BitVec.add_left_inj base.toBitVec).mp
  simpa only [Int64.toBitVec_add,BitVec.add_comm] using congrArg Int64.toBitVec same

/-- The actual error CALL derives its complete handler resources across its real return-word store. -/
theorem text_damage_call_resources_exec (owned : BitVec 64 → Prop) (data current : MachineData)
    (base : Int64) (pending : ByteArray) (resources : TextDamageResources owned data base pending)
    (memory : current.dmem=data.dmem) (stack : current.regs.rsp=data.regs.rsp) :
    runsWith (optionalCpuEngine textCpu) (base+Int64.ofInt (-2672))
      (fun state => DamagedInitialResources owned state.data (base+Int64.ofInt (-2672)) pending)
      1 ⟨current,base+442⟩ := by
  obtain ⟨old,slot⟩ := resources.slot
  have code : BytesAt current.dmem base.toBitVec readerPutTextBytes := by rw [memory]; exact resources.code
  have currentSlot : Mem.loadInt current.dmem (current.regs.rsp.toBitVec-8#64) 8=some old := by
    rw [memory,stack]
    exact slot
  refine text_damage_call_exec current base (base+Int64.ofInt (-2672)) old 0 _ code
    (text_damage_target_distinct base 442 (by decide)) currentSlot ?_
  have callFrame := nearCallData_memory
    (DamagedInitialRead owned (spanDamageProjection data) (base+Int64.ofInt (-2672)))
    current (base+447) (by simpa only [stack] using resources.separate)
  have frame : ∀ address, DamagedInitialRead owned (spanDamageProjection data)
      (base+Int64.ofInt (-2672)) address →
      (nearCallData current (base+447)).dmem.get? address=(spanDamageProjection data).dmem.get? address := by
    intro address member
    exact (callFrame address member).trans (congrArg (fun ram => ram.get? address) memory)
  have calledStack : (nearCallData current (base+447)).regs.rsp=(spanDamageProjection data).regs.rsp := by
    simp only [nearCallData,eqCallData,spanDamageProjection,stack]
  have ready := DamagedInitialResources.stackFrame owned (spanDamageProjection data)
    (nearCallData current (base+447)) (base+Int64.ofInt (-2672)) pending resources.handler frame calledStack
  rw [runsWith,if_pos rfl]
  exact ready

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_damage_target_distinct
#print axioms Mochi.Machine.Mread.text_damage_call_resources_exec
