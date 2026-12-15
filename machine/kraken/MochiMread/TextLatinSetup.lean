import MochiMread.TextLatinSetupSteps

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
attribute [local irreducible] runsWith

/-- The real source-pointer setup selects the body or empty-input epilogue using its unsigned comparison. -/
theorem text_latin_setup_exec (data : MachineData) (base stop : Int64)
    (pointer : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutTextBytes)
    (outside : ∀ position : Nat, position∈[186,193,200,205,208,211,214] → base+Int64.ofNat position≠stop)
    (pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (pointer.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        r8 := pointer+data.regs.rbp
        r9 := data.regs.r9+(pointer+data.regs.rbp)
        r10 := UInt64.ofBitVec (base+2118240).toBitVec
        rdi := 1} →
      runsWith (optionalCpuEngine textCpu) stop post fuel
        ⟨current,base+(if (pointer+data.regs.rbp).toNat<
          (data.regs.r9+(pointer+data.regs.rbp)).toNat then 216 else 267)⟩) :
    runsWith (optionalCpuEngine textCpu) stop post (fuel+7) ⟨data,base+186⟩ := by
  apply text_latin_pointer_load_exec data base stop pointer (fuel+6) post code
    (outside 186 (by decide)) pointerWord
  intro loaded loadedMemory loadedVectors loadedRegisters
  apply text_latin_buffer_address_exec loaded base stop (fuel+5) post
    (by simpa only [loadedMemory] using code) (outside 193 (by decide))
  intro buffered bufferedMemory bufferedVectors bufferedRegisters
  apply text_latin_pointer_values_exec buffered base stop (fuel+2) post
    (by simpa only [bufferedMemory,loadedMemory] using code)
    ⟨outside 200 (by decide),outside 205 (by decide),outside 208 (by decide)⟩
  intro prepared preparedMemory preparedVectors preparedRegisters
  apply text_latin_source_compare_exec prepared base stop (fuel+1) post
    (by simpa only [preparedMemory,bufferedMemory,loadedMemory] using code) (outside 211 (by decide))
  intro compared comparedMemory comparedVectors comparedRegisters carry
  apply text_latin_source_branch_exec compared base stop fuel post
    (by simpa only [comparedMemory,preparedMemory,bufferedMemory,loadedMemory] using code)
    (outside 214 (by decide))
  have registers : compared.regs={data.regs with
      r8 := pointer+data.regs.rbp
      r9 := data.regs.r9+(pointer+data.regs.rbp)
      r10 := UInt64.ofBitVec (base+2118240).toBitVec
      rdi := 1} := by
    rw [comparedRegisters,preparedRegisters,bufferedRegisters,loadedRegisters]
  have continued := resume compared
    (comparedMemory.trans (preparedMemory.trans (bufferedMemory.trans loadedMemory)))
    (comparedVectors.trans (preparedVectors.trans (bufferedVectors.trans loadedVectors))) registers
  simpa only [carry,preparedRegisters,bufferedRegisters,loadedRegisters,decide_eq_true_eq] using continued

/-- On a non-wrapping mapped source, the actual initial branch enters the loop exactly for positive lengths. -/
theorem text_latin_initial_guard (origin length : UInt64)
    (nonwrapping : origin.toNat+length.toNat<18446744073709551616) :
    (origin.toNat<(length+origin).toNat) ↔ 0<length.toNat := by
  have addition : (length+origin).toNat=length.toNat+origin.toNat := by
    rw [UInt64.toNat_add]
    apply Nat.mod_eq_of_lt
    omega
  rw [addition]
  omega

/-- A zero-length source follows the original bypass even for modular base addresses. -/
theorem text_latin_empty_guard (origin : UInt64) :
    ¬origin.toNat<((0 : UInt64)+origin).toNat := by
  simp

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_setup_exec
#print axioms Mochi.Machine.Mread.text_latin_initial_guard
#print axioms Mochi.Machine.Mread.text_latin_empty_guard
