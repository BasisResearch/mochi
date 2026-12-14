import MochiMread.SpanStores

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual MOV and SHR retain the length word and extract its original high flag. -/
theorem span_flag_shift_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+152≠stop ∧ base+155≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := data.regs.rax,
        rax := UInt64.ofBitVec (data.regs.rax.toBitVec >>> 63)} →
      runsWith execute stop post fuel ⟨current,base+159⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+152⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (span_fetch_152 _ base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (span_fetch_155 _ base code) ?_
  simp_mmap_at
  intro auxiliaryFlag overflowFlag
  apply resume
  · rfl
  · rfl
  · simp only [show ((63#64).take 8).toNat &&& 63=63 by decide]

/-- The actual bit reset clears the length flag through every allowed flag outcome. -/
theorem span_reset_value_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes) (outside : base+159≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := UInt64.ofBitVec (data.regs.rdx.toBitVec &&& 0x7fffffffffffffff#64)} →
      runsWith (optionalCpuEngine spanCpu) stop post fuel ⟨current,base+164⟩) :
    runsWith (optionalCpuEngine spanCpu) stop post (fuel+1) ⟨data,base+159⟩ := by
  refine span_reset_exec data base stop fuel post code (by simpa using outside) ?_
  simp only [spanBitResetInstruction,Effects.All]
  intro flags
  simp only [Int64.add_assoc,show (Int64.ofNat 159+5 : Int64)=164 by decide]
  apply resume <;> rfl

/-- All three native instructions compute the old Lean length remainder and high-bit word. -/
theorem span_flag_values_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : ∀ pc : Nat, pc ∈ [152,155,159] → base+Int64.ofNat pc≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := UInt64.ofBitVec (data.regs.rax.toBitVec &&& 0x7fffffffffffffff#64),
        rax := UInt64.ofBitVec (data.regs.rax.toBitVec >>> 63)} →
      runsWith (optionalCpuEngine spanCpu) stop post fuel ⟨current,base+164⟩) :
    runsWith (optionalCpuEngine spanCpu) stop post (fuel+3) ⟨data,base+152⟩ := by
  refine span_flag_shift_exec _ span_scalar_executor data base stop (fuel+1) post code
    ⟨outside 152 (by decide),outside 155 (by decide)⟩ ?_
  intro shifted memory vectors registers
  refine span_reset_value_exec shifted base stop fuel post
    (by simpa only [memory] using code) (outside 159 (by decide)) ?_
  intro reset resetMemory resetVectors resetRegisters
  apply resume reset
  · exact resetMemory.trans memory
  · exact resetVectors.trans vectors
  · rw [resetRegisters,registers]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_flag_shift_exec
#print axioms Mochi.Machine.Mread.span_reset_value_exec
#print axioms Mochi.Machine.Mread.span_flag_values_exec
