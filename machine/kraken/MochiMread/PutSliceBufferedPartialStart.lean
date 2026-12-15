import MochiMread.PutSliceBufferedFillingBody

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The actual positive-length and nonfull-buffer guards retain the complete original entry checkpoint. -/
structure PutSlicePartialStart (data enteredData current : MachineData) (base : Int64)
    (counter : UInt64) (pending : ByteArray) : Prop where
  entered : PutSliceSmallEntered data base counter enteredData
  memory : current.dmem=enteredData.dmem
  vectors : current.zmms=enteredData.zmms
  registers : current.regs={enteredData.regs with
    rdx := UInt64.ofNat pending.size,
    r10 := UInt64.ofBitVec (base+2119808).toBitVec}

/-- Twenty-six real instructions reach the first capacity calculation from the original nonfull-buffer call. -/
theorem put_slice_partial_before_copy_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (short : pending.size<65536) :
    Eventually errorMachine (fun final => final.cpu.pc=base+280 ∧
      (∃ entered : MachineData, PutSlicePartialStart data entered final.cpu.data base counter pending) ∧
      final.world=⟨initial,none⟩) ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entry := error_cpu_block_world (base+235)
    (fun state => PutSliceSmallEntered data base counter state.data) 18 ⟨data,base⟩ ⟨initial,none⟩ rfl inputs.entry_exec
  apply eventually_trans errorMachine _ _ _ entry
  rintro ⟨⟨enteredData,pc⟩,world⟩ ⟨position,entered,sameWorld⟩
  change pc=base+235 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have frame := entered.buffered_original_frame inputs
  have code := bytesAt_frame frame inputs.codeOwned inputs.code
  have length : enteredData.regs.r9=data.regs.rcx := by rw [entered.registers]
  let lengthPost := fun current : MachineState => current.data.dmem=enteredData.dmem ∧
    current.data.zmms=enteredData.zmms ∧ current.data.regs=enteredData.regs
  have sized : runsWith (optionalCpuEngine errorCpu) (base+257) lengthPost 4 ⟨enteredData,base+235⟩ := by
    apply put_slice_small_length_exec (optionalCpuEngine errorCpu) error_scalar_executor enteredData base (base+257)
      0 lengthPost code (by
        intro offset member
        have bounded : offset<257 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 257 (by omega) (by decide) (by omega))
      (by simpa only [length] using inputs.small)
      (by
        intro zero
        have positive := inputs.nonempty
        rw [length] at zero
        rw [zero] at positive
        exact Nat.lt_irrefl 0 positive)
    intro current memory vectors registers
    simp only [runsWith,↓reduceIte]
    exact ⟨memory,vectors,registers⟩
  have reached := error_cpu_block_world (base+257) lengthPost 4 ⟨enteredData,base+235⟩ ⟨initial,none⟩ rfl sized
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨sizedData,pc⟩,world⟩ ⟨position,⟨sizeMemory,sizeVectors,sizeRegisters⟩,sameWorld⟩
  change pc=base+257 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  change sizedData.dmem=enteredData.dmem at sizeMemory
  change sizedData.zmms=enteredData.zmms at sizeVectors
  change sizedData.regs=enteredData.regs at sizeRegisters
  have count : Mem.loadInt sizedData.dmem (base+2119776).toBitVec 8=some (pending.size : Int) := by
    rw [sizeMemory,loadInt_frame _ 8 frame inputs.countOwned]
    exact inputs.countWord
  have notFull : (UInt64.ofNat pending.size).toNat≠65536 := by rw [inputs.pending_word.1]; omega
  have native : runsWith (optionalCpuEngine errorCpu) (base+280)
      (fun state => ∃ entered : MachineData, PutSlicePartialStart data entered state.data base counter pending)
      4 ⟨sizedData,base+257⟩ := by
    apply put_slice_buffer_dispatch_exec (optionalCpuEngine errorCpu) error_scalar_executor sizedData base (base+280)
      (UInt64.ofNat pending.size) 0 _ (by simpa only [sizeMemory] using code) (by
        intro offset member
        have bounded : offset<280 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 280 (by omega) (by decide) (by omega))
      (by simpa only [inputs.pending_word.1] using count)
    intro current memory vectors registers
    simp only [notFull,ite_false]
    apply runsWith_stop (optionalCpuEngine errorCpu) (base+280)
      (fun state => ∃ entered : MachineData, PutSlicePartialStart data entered state.data base counter pending)
      0 ⟨current,base+280⟩ rfl
    refine ⟨enteredData,entered,memory.trans sizeMemory,vectors.trans sizeVectors,?_⟩
    simpa only [sizeRegisters] using registers
  exact error_cpu_block_world _ _ 4 ⟨sizedData,base+257⟩ ⟨initial,none⟩ rfl native

/-- The first native capacity calculation still sees every original selected source and caller byte. -/
theorem PutSlicePartialStart.original_frame {retained owned data entered current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (start : PutSlicePartialStart data entered current base counter pending) :
    ∀ address, owned address → current.dmem.get? address=data.dmem.get? address := by
  rw [start.memory]
  exact start.entered.buffered_original_frame inputs

/-- Before the first copy, the mapped selected source represents exactly the unchanged old extraction. -/
theorem PutSlicePartialStart.source_bytes {retained owned data entered current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (start : PutSlicePartialStart data entered current base counter pending) :
    BytesAt current.dmem current.regs.r8.toBitVec
      (bytes.extract data.regs.rdx.toNat (data.regs.rdx.toNat+data.regs.rcx.toNat)).toList := by
  simpa only [start.memory,start.registers] using start.entered.buffered_source_bytes inputs

/-- Every selected source byte remains in the declared stable region before the first native copy. -/
theorem PutSlicePartialStart.source_owned {retained owned data entered current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (start : PutSlicePartialStart data entered current base counter pending) :
    ∀ index, index<current.regs.r9.toNat → owned (current.regs.r8.toBitVec+BitVec.ofNat 64 index) := by
  simpa only [start.registers] using start.entered.buffered_source_owned inputs

/-- The complete old pending prefix remains represented before the first native byte store. -/
theorem PutSlicePartialStart.pending_bytes {retained owned data entered current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (start : PutSlicePartialStart data entered current base counter pending) :
    BytesAt current.dmem (base+2119808).toBitVec pending.toList := by
  rw [start.memory]
  apply bytesAt_frame (owned := fun address =>
    ∃ index : Nat, index<65536 ∧ address=(base+2119808).toBitVec+BitVec.ofNat 64 index)
  · rintro address ⟨index,bounded,rfl⟩
    exact start.entered.buffered_buffer_frame inputs index bounded
  · intro index bounded
    refine ⟨index,?_,rfl⟩
    have capacity := inputs.pendingBound
    have length : pending.toList.length=pending.size := Mochi.Impl.BA.length_toList pending
    omega
  · exact inputs.prefixBytes

end Mochi.Machine.Mread
