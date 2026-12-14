import MochiMread.ErrorWriteResources

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- A positive partial response reaches the next actual syscall with count and pointer advanced. -/
theorem die3_partial_advance_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : ∀ offset : Nat, offset ∈ [111,114,96,99,102,104] → base+Int64.ofNat offset≠stop)
    (positive : 0<data.regs.rax.toNat) (signed : data.regs.rax.toNat<2^63)
    (shortWrite : data.regs.rax.toNat<data.regs.rdx.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 1,rsi := data.regs.rsi+data.regs.rax,rdx := data.regs.rdx-data.regs.rax} →
      runsWith execute stop post fuel ⟨current,base+109⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+111⟩ := by
  have different : data.regs.rdx.toBitVec-data.regs.rax.toBitVec≠0#64 := by
    intro equal
    have same := congrArg (fun bits : BitVec 64 => bits+data.regs.rax.toBitVec) equal
    simp only [BitVec.sub_add_cancel,BitVec.zero_add] at same
    have numbers := congrArg BitVec.toNat same
    change data.regs.rdx.toNat=data.regs.rax.toNat at numbers
    omega
  refine die3_positive_advance_exec execute executor data base stop (fuel+1) post code
    (fun offset member => outside offset (by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)) positive signed ?_
  intro advanced memory vectors registers
  simp only [different,↓reduceIte]
  refine die3_write_number_exec execute executor advanced base stop fuel post
    (by simpa only [memory] using code) (outside 104 (by decide)) ?_
  intro current sameMemory sameVectors sameRegisters
  apply resume
  · exact sameMemory.trans memory
  · exact sameVectors.trans vectors
  · rw [sameRegisters,registers]

end Mochi.Machine.Mread
