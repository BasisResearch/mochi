import MochiMread.NumberOutputInit

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual four output-entry instructions load the pending count and all three native addresses. -/
theorem put_number_output_setup_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (count : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [131,138,143,148] → base+Int64.ofNat offset ≠ stop)
    (readable : Mem.loadInt data.dmem (base+2121456).toBitVec 8=some (count.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rdx := count
          r8 := data.regs.rsp+data.regs.rcx-32
          r10 := data.regs.rsp-33
          rbx := UInt64.ofBitVec (base+2121488).toBitVec } →
      runsWith execute stop post fuel ⟨current,base+155⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+131⟩ := by
  apply put_number_count_load_exec execute executor data base stop count (fuel+3) post code
    (outside 131 (by decide)) readable
  intro counted countMemory countVectors countRegisters
  have countCode : BytesAt counted.dmem base.toBitVec putNumberBytes := by simpa only [countMemory] using code
  apply put_number_source_pointer_exec execute executor counted base stop (fuel+2) post countCode
    (outside 138 (by decide))
  intro sourced sourceMemory sourceVectors sourceRegisters
  have sourceCode : BytesAt sourced.dmem base.toBitVec putNumberBytes := by
    simpa only [sourceMemory,countMemory] using code
  apply put_number_sentinel_exec execute executor sourced base stop (fuel+1) post sourceCode
    (outside 143 (by decide))
  intro sentinel sentinelMemory sentinelVectors sentinelRegisters
  have sentinelCode : BytesAt sentinel.dmem base.toBitVec putNumberBytes := by
    simpa only [sentinelMemory,sourceMemory,countMemory] using code
  apply put_number_buffer_pointer_exec execute executor sentinel base stop fuel post sentinelCode
    (outside 148 (by decide))
  intro current memory vectors registers
  apply resume
  · exact memory.trans (sentinelMemory.trans (sourceMemory.trans countMemory))
  · exact vectors.trans (sentinelVectors.trans (sourceVectors.trans countVectors))
  · simp only [registers,sentinelRegisters,sourceRegisters,countRegisters]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_output_setup_exec
