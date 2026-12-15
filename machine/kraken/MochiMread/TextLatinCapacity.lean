import MochiMread.TextLatinCapacitySteps

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

theorem text_latin_room_flag (length : UInt64) (bounded : length.toNat≤65536) :
    (decide ((length+2).toNat<65536) ||
      ((length+2).toBitVec-65536#64==0#64))=decide (length.toNat≤65534) := by
  rw [text_latin_capacity_flags]
  have addition : (length+2).toNat=length.toNat+2 := by
    rw [UInt64.toNat_add]
    apply Nat.mod_eq_of_lt
    change length.toNat+2<18446744073709551616
    omega
  rw [addition]
  congr 1
  apply propext
  omega

theorem text_latin_capacity_exec (data : MachineData) (base stop : Int64)
    (length : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : base+216≠stop ∧ base+223≠stop ∧ base+227≠stop ∧
      base+231≠stop ∧ base+237≠stop)
    (countWord : Mem.loadInt data.dmem (base+2118208).toBitVec 8=some (length.toNat : Int))
    (bounded : length.toNat≤65536)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := length,rax := length+2,rcx := length+1} →
      runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if length.toNat≤65534 then 239 else 320)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+5) ⟨data,base+216⟩ := by
  refine text_latin_count_load_exec data base stop length (fuel+4) post code outside.1 countWord ?_
  intro loaded loadedMemory loadedVectors loadedRegisters
  have loadedCode : BytesAt loaded.dmem base.toBitVec readerPutTextBytes := by
    rw [loadedMemory]
    exact code
  refine text_latin_count_values_exec loaded base stop (fuel+2) post loadedCode
    ⟨outside.2.1,outside.2.2.1⟩ ?_
  intro prepared preparedMemory preparedVectors preparedRegisters
  have preparedCode : BytesAt prepared.dmem base.toBitVec readerPutTextBytes := by
    rw [preparedMemory,loadedMemory]
    exact code
  have registers : prepared.regs={data.regs with rdx := length,rax := length+2,rcx := length+1} := by
    simp only [preparedRegisters,loadedRegisters]
  refine text_latin_capacity_compare_exec prepared base stop (fuel+1) post preparedCode outside.2.2.2.1 ?_
  intro compared comparedMemory comparedVectors comparedRegisters carryFlag zeroFlag
  have comparedCode : BytesAt compared.dmem base.toBitVec readerPutTextBytes := by
    rw [comparedMemory]
    exact preparedCode
  apply text_latin_capacity_branch_exec compared base stop fuel post comparedCode outside.2.2.2.2
  have flags : (compared.status.cf || compared.status.zf)=decide (length.toNat≤65534) := by
    rw [carryFlag,zeroFlag,registers]
    exact text_latin_room_flag length bounded
  have continued := resume compared (comparedMemory.trans (preparedMemory.trans loadedMemory))
    (comparedVectors.trans (preparedVectors.trans loadedVectors)) (comparedRegisters.trans registers)
  simpa only [flags,decide_eq_true_eq] using continued

end Mochi.Machine.Mread
