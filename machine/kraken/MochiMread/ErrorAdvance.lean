import MochiMread.ErrorExitWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- Every positive write executes the response guard and exact pointer/count advancement. -/
theorem die3_positive_advance_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : ∀ offset : Nat, offset ∈ [111,114,96,99,102] → base+Int64.ofNat offset≠stop)
    (positive : 0<data.regs.rax.toNat) (signed : data.regs.rax.toNat<2^63)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := data.regs.rsi+data.regs.rax,rdx := data.regs.rdx-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+
        (if data.regs.rdx.toBitVec-data.regs.rax.toBitVec=0#64 then 135 else 104)⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+111⟩ := by
  have good : ¬(data.regs.rax.toNat=0 ∨ 2^63≤data.regs.rax.toNat) := by omega
  refine die3_response_exec execute executor data base stop (fuel+3) post code
    ⟨outside 111 (by decide),outside 114 (by decide)⟩ ?_
  intro tested memory vectors registers
  simp only [good,↓reduceIte]
  refine die3_retry_exec execute executor tested base stop fuel post
    (by simpa only [memory] using code)
    (fun offset member => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)) ?_
  intro current sameMemory sameVectors sameRegisters
  simp only [registers]
  apply resume
  · exact sameMemory.trans memory
  · exact sameVectors.trans vectors
  · rw [sameRegisters,registers]

end Mochi.Machine.Mread
