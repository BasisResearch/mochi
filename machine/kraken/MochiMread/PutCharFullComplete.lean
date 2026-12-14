import MochiMread.PutCharLoop

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The nine actual entry instructions retain the character and establish the full-buffer write. -/
theorem put_char_full_entry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,7,10,17,48,55,60,63,64] → base+.ofNat offset ≠ stop)
    (count : Mem.loadInt data.dmem (base+2121184).toBitVec 8=some 65536)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        {data.regs with
          rax := 1
          rdi := 1
          rdx := 65536
          rsi := UInt64.ofBitVec (base+2121216).toBitVec
          r8 := UInt64.ofBitVec (base+2121216).toBitVec
          r9 := UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 data.regs.rdi.toBitVec))} →
      runsWith execute stop post fuel ⟨current,base+67⟩) :
    runsWith execute stop post (fuel+9) ⟨data,base⟩ := by
  apply put_char_entry_exec execute executor data base stop 65536 (fuel+5) post code (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl | rfl <;> simp)
    (by simpa only [show (65536 : UInt64).toNat=65536 by decide,
      show ((65536 : Nat) : Int)=65536 by rfl] using count)
  intro entered enterMemory enterVectors enterRegisters
  simp only [↓reduceIte]
  have enterCode : BytesAt entered.dmem base.toBitVec putCharBytes := by simpa only [enterMemory] using code
  apply put_char_full_pointer_exec execute executor entered base stop (fuel+4) post enterCode (outside 48 (by decide))
  intro pointer pointerMemory pointerVectors pointerRegisters
  have pointerCode : BytesAt pointer.dmem base.toBitVec putCharBytes := by
    simpa only [pointerMemory,enterMemory] using code
  apply put_char_full_write_prepare_exec execute executor pointer base stop fuel post pointerCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    rcases member with rfl | rfl | rfl | rfl <;> simp)
  intro prepared prepareMemory prepareVectors prepareRegisters
  apply resume
  · exact prepareMemory.trans (pointerMemory.trans enterMemory)
  · exact prepareVectors.trans (pointerVectors.trans enterVectors)
  · rw [prepareRegisters,pointerRegisters,enterRegisters]

/-- Every full-buffer call completes through the real write loop and final character insertion. -/
theorem put_char_full_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64) (oldByte : Int)
    (resources : PutCharFullResources owned caller base stop payload oldByte) :
    Eventually outputMachine
      (PutCharResult owned caller base stop initial payload caller.regs.rdi.toUInt8)
      ⟨⟨caller,base⟩,⟨initial,none⟩⟩ := by
  let nextPost := fun state : MachineState =>
    state.data.dmem=caller.dmem ∧ state.data.zmms=caller.zmms ∧ state.data.regs=
      {caller.regs with
        rax := 1
        rdi := 1
        rdx := 65536
        rsi := UInt64.ofBitVec (base+2121216).toBitVec
        r8 := UInt64.ofBitVec (base+2121216).toBitVec
        r9 := UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 caller.regs.rdi.toBitVec))}
  have prepared : runsWith (optionalCpuEngine kernelCpu) (base+67) nextPost 9 ⟨caller,base⟩ := by
    apply put_char_full_entry_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor caller base (base+67)
      0 nextPost resources.code (by
        intro offset member
        have different : offset ≠ 67 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        have bounded : offset < 118 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 67 (by omega) (by decide) different) resources.countWord
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,vectors,registers⟩
  have reached := runsWith_output_world (base+67) nextPost 9 ⟨caller,base⟩ ⟨initial,none⟩ rfl prepared
  apply eventually_trans outputMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,world⟩ ⟨position,facts,sameWorld⟩
  change pc=base+67 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  change current.dmem=caller.dmem ∧ current.zmms=caller.zmms ∧ current.regs=
    {caller.regs with
      rax := 1
      rdi := 1
      rdx := 65536
      rsi := UInt64.ofBitVec (base+2121216).toBitVec
      r8 := UInt64.ofBitVec (base+2121216).toBitVec
      r9 := UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 caller.regs.rdi.toBitVec))} at facts
  obtain ⟨memory,vectors,registers⟩ := facts
  apply put_char_loop_world owned caller initial payload caller.regs.rdi.toUInt8 base stop oldByte resources
    65536 0 ⟨⟨current,base+67⟩,⟨initial,none⟩⟩ (by decide)
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,rfl⟩
  · exact ⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
      by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
  · rw [registers]
  · rw [registers]
  · rw [registers]
    change (65536 : UInt64).toNat=65536
    decide
  · simp only [registers,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero]
  · rw [registers]
  · rw [registers]
    exact put_char_argument_byte caller.regs.rdi
  · exact resources.full.symm
  · simp only [List.take_zero,List.append_nil]

end Mochi.Machine.Mread.Syscall
