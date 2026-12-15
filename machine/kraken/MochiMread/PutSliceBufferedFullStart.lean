import MochiMread.PutSliceBufferedReturn

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The original entry checkpoint followed by the actual full-buffer guard. -/
structure PutSliceFullStart (data enteredData current : MachineData) (base : Int64) (counter : UInt64) : Prop where
  entered : PutSliceSmallEntered data base counter enteredData
  memory : current.dmem=enteredData.dmem
  vectors : current.zmms=enteredData.zmms
  registers : current.regs={enteredData.regs with rdx := 65536,r10 := UInt64.ofBitVec (base+2119808).toBitVec}

/-- Twenty-six actual instructions reach the inline flush from the original full-buffer call. -/
theorem put_slice_full_before_flush_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld)
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536) :
    Eventually errorMachine (fun final => final.cpu.pc=base+392 ∧
      (∃ entered : MachineData, PutSliceFullStart data entered final.cpu.data base counter) ∧
      final.world=⟨initial,none⟩) ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entry := error_cpu_block_world (base+235)
    (fun state => PutSliceSmallEntered data base counter state.data) 18 ⟨data,base⟩ ⟨initial,none⟩ rfl
    inputs.entry_exec
  apply eventually_trans errorMachine _ _ _ entry
  rintro ⟨⟨enteredData,pc⟩,world⟩ ⟨position,entered,sameWorld⟩
  change pc=base+235 at position
  subst pc
  change world=⟨initial,none⟩ at sameWorld
  subst world
  have frame := entered.buffered_original_frame inputs
  have code := bytesAt_frame frame inputs.codeOwned inputs.code
  have count : Mem.loadInt enteredData.dmem (base+2119776).toBitVec 8=some 65536 := by
    rw [loadInt_frame _ 8 frame inputs.countOwned]
    simpa only [full,show ((65536 : Nat) : Int)=65536 by rfl] using inputs.countWord
  have length : enteredData.regs.r9=data.regs.rcx := by rw [entered.registers]
  have native : runsWith (optionalCpuEngine errorCpu) (base+392)
      (fun current => ∃ entered : MachineData, PutSliceFullStart data entered current.data base counter)
      8 ⟨enteredData,base+235⟩ := by
    apply put_slice_full_buffer_entry_exec (optionalCpuEngine errorCpu) error_scalar_executor enteredData
      base (base+392) 0 _ code (by
        intro offset member
        have small : offset<392 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
          omega
        exact relative_pc_ne base offset 392 (by omega) (by decide) (by omega)) count
      (by simpa only [length] using inputs.small)
      (by
        intro zero
        have positive := inputs.nonempty
        rw [length] at zero
        rw [zero] at positive
        exact Nat.lt_irrefl 0 positive)
    intro current memory vectors registers
    exact runsWith_stop (optionalCpuEngine errorCpu) (base+392)
      (fun current => ∃ entered : MachineData, PutSliceFullStart data entered current.data base counter)
      0 ⟨current,base+392⟩ rfl ⟨enteredData,entered,memory,vectors,registers⟩
  exact error_cpu_block_world _ _ 8 ⟨enteredData,base+235⟩ ⟨initial,none⟩ rfl native

/-- The real entry and guards retain the complete original physical pending buffer. -/
theorem PutSliceFullStart.pending_bytes {retained owned data entered current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (start : PutSliceFullStart data entered current base counter) :
    BytesAt current.dmem (base+2119808).toBitVec pending.toList := by
  rw [start.memory]
  apply bytesAt_frame (owned := fun address =>
    ∃ index : Nat, index<65536 ∧ address=(base+2119808).toBitVec+BitVec.ofNat 64 index)
  · rintro address ⟨index,bounded,rfl⟩
    exact start.entered.buffered_buffer_frame inputs index bounded
  · intro index bounded
    have length : pending.toList.length=pending.size := Mochi.Impl.BA.length_toList pending
    refine ⟨index,?_,rfl⟩
    have capacity := inputs.pendingBound
    omega
  · exact inputs.prefixBytes

/-- Original physical resources establish every input to the complete native inline-flush theorem. -/
theorem PutSliceFullStart.inline_resources {retained owned data entered current base stop bytes pending counter}
    (inputs : PutSliceBufferedInputs retained owned data base stop bytes pending counter)
    (start : PutSliceFullStart data entered current base counter)
    (full : pending.size=65536)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    PutSliceInlineResources current base pending := by
  refine ⟨?_,start.pending_bytes inputs,full,admission⟩
  rw [start.memory]
  exact bytesAt_frame (start.entered.buffered_original_frame inputs) inputs.codeOwned inputs.code

end Mochi.Machine.Mread
