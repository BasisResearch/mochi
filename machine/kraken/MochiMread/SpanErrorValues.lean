import MochiMread.SpanErrorReset
import MochiMread.SpanValues

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

theorem span_error_reset_value_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes) (outside : base+159≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := UInt64.ofBitVec (data.regs.rdx.toBitVec &&& 0x7fffffffffffffff#64)} →
      runsWith (optionalCpuEngine spanErrorCpu) stop post fuel ⟨current,base+164⟩) :
    runsWith (optionalCpuEngine spanErrorCpu) stop post (fuel+1) ⟨data,base+159⟩ := by
  refine span_error_reset_exec data base stop fuel post code (by simpa using outside) ?_
  simp only [spanBitResetInstruction,Effects.All]
  intro flags
  simp only [Int64.add_assoc,show (Int64.ofNat 159+5 : Int64)=164 by decide]
  apply resume <;> rfl

/-- All three native instructions compute the old Lean length remainder and high-bit word. -/
theorem span_error_flag_values_exec (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : ∀ pc : Nat, pc ∈ [152,155,159] → base+Int64.ofNat pc≠stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := UInt64.ofBitVec (data.regs.rax.toBitVec &&& 0x7fffffffffffffff#64),
        rax := UInt64.ofBitVec (data.regs.rax.toBitVec >>> 63)} →
      runsWith (optionalCpuEngine spanErrorCpu) stop post fuel ⟨current,base+164⟩) :
    runsWith (optionalCpuEngine spanErrorCpu) stop post (fuel+3) ⟨data,base+152⟩ := by
  refine span_flag_shift_exec _ span_error_scalar_executor data base stop (fuel+1) post code
    ⟨outside 152 (by decide),outside 155 (by decide)⟩ ?_
  intro shifted memory vectors registers
  refine span_error_reset_value_exec shifted base stop fuel post
    (by simpa only [memory] using code) (outside 159 (by decide)) ?_
  intro reset resetMemory resetVectors resetRegisters
  apply resume reset
  · exact resetMemory.trans memory
  · exact resetVectors.trans vectors
  · rw [resetRegisters,registers]

end Mochi.Machine.Mread
