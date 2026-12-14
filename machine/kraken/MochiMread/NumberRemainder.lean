import MochiMread.NumberDigitPrefix

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 100000
attribute [local irreducible] runsWith

/-- The three actual quotient-address instructions subtract exactly ten times the current quotient. -/
theorem put_number_remainder_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putNumberBytes)
    (outside : ∀ offset : Nat, offset ∈ [97,101,104] → base+Int64.ofNat offset ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        { data.regs with
          rax := UInt64.ofBitVec (data.regs.rax.toBitVec-data.regs.rdx.toBitVec*10#64)
          rcx := UInt64.ofBitVec (data.regs.rdx.toBitVec*10#64) } →
      runsWith execute stop post fuel ⟨current,base+107⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+97⟩ := by
  apply put_number_times_five_exec execute executor data base stop (fuel+2) post code
    (outside 97 (by decide))
  intro five memory vectors registers
  have fiveCode : BytesAt five.dmem base.toBitVec putNumberBytes := by simpa only [memory] using code
  apply put_number_double_sub_exec execute executor five base stop fuel post fiveCode
    ⟨outside 101 (by decide),outside 104 (by decide)⟩
  intro current finalMemory finalVectors finalRegisters
  apply resume
  · exact finalMemory.trans memory
  · exact finalVectors.trans vectors
  · rw [finalRegisters,registers]
    change
      { data.regs with
        rax := UInt64.ofBitVec (data.regs.rax.toBitVec-
          ((data.regs.rdx.toBitVec+data.regs.rdx.toBitVec*4#64)+
           (data.regs.rdx.toBitVec+data.regs.rdx.toBitVec*4#64)))
        rcx := UInt64.ofBitVec
          ((data.regs.rdx.toBitVec+data.regs.rdx.toBitVec*4#64)+
           (data.regs.rdx.toBitVec+data.regs.rdx.toBitVec*4#64)) }=_
    rw [number_double_five]

/-- The emitted 32-bit index move retains every supported digit count exactly. -/
theorem number_counter_move (counter : UInt64) (bounded : counter.toNat < 20) :
    UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 counter.toBitVec))=counter := by
  apply UInt64.toNat_inj.mp
  change ((counter.toBitVec.setWidth 32).setWidth 64).toNat=counter.toNat
  simp only [BitVec.toNat_setWidth,UInt64.toNat_toBitVec]
  omega

/-- The emitted 32-bit increment is the nonwrapping native successor of every supported digit count. -/
theorem number_counter_increment (counter : UInt64) (bounded : counter.toNat < 20) :
    UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 counter.toBitVec+1#32))=counter+1 := by
  apply UInt64.toNat_inj.mp
  change ((counter.toBitVec.setWidth 32+1#32).setWidth 64).toNat=(counter+1).toNat
  simp only [BitVec.toNat_setWidth,BitVec.toNat_add,UInt64.toNat_toBitVec,UInt64.toNat_add,
    show (1#32).toNat=1 by rfl,show (1 : UInt64).toNat=1 by rfl]
  omega

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_remainder_exec
#print axioms Mochi.Machine.Mread.number_counter_move
#print axioms Mochi.Machine.Mread.number_counter_increment
