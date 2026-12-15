import MochiMread.BufferedAdviceOwned
import MochiMread.BufferedAdviceBytes
import MochiMread.PutSliceBufferedFullStart

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- The real post-maintenance entry followed by the actual full-buffer guard. -/
structure PutSliceAdvisedFullStart (data enteredData current : MachineData) (base : Int64)
    (counter : UInt64) (initial : OutputWorld) : Prop where
  entered : PutSliceDispatchComplete data base counter initial ⟨⟨enteredData,base+235⟩,⟨initial,none⟩⟩
  memory : current.dmem=enteredData.dmem
  vectors : current.zmms=enteredData.zmms
  registers : current.regs={enteredData.regs with rdx := 65536,r10 := UInt64.ofBitVec (base+2119808).toBitVec}

/-- The original entry and optional advice reach the inline full-buffer flush before any new byte is copied. -/
theorem put_slice_advised_full_before_flush_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (bytes pending : ByteArray) (counter : UInt64) (initial : OutputWorld) (count : Nat)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∃ input : Input OutputWorld,
      input.state=⟨current,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (fun final => final.cpu.pc=base+392 ∧
      (∃ enteredData : MachineData, PutSliceAdvisedFullStart data enteredData final.cpu.data base counter initial) ∧
      final.world=⟨initial,none⟩) ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have entry := put_slice_dispatch_complete_world (PutSlicePreOwned owned base) data base counter initial count
    inputs.code (fun index within => Or.inl (inputs.codeOwned index within))
    (fun index within => Or.inr (Or.inr ⟨index,within,rfl⟩)) inputs.pre_separate inputs.slots inputs.counterWord
    (by simpa only [←inputs.sizeEq] using inputs.lengthAdmitted)
    (by simpa only [←inputs.sizeEq] using inputs.offsetAdmitted)
    (by have bounded := inputs.small; omega) maps admission
  apply eventually_trans adviceMachine _ _ _ entry
  rintro ⟨⟨enteredData,pc⟩,output⟩ completed
  have position := completed.continuation
  change pc=base+235 at position
  subst pc
  have sameWorld := completed.output
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have code := completed.code_preserved owned inputs.code inputs.codeOwned inputs.separate
  have countWord : Mem.loadInt enteredData.dmem (base+2119776).toBitVec 8=some 65536 := by
    rw [loadInt_frame _ 8 (completed.original_frame owned inputs.separate inputs.counterDisjoint) inputs.countOwned]
    simpa only [full,show ((65536 : Nat) : Int)=65536 by rfl] using inputs.countWord
  have native : runsWith (optionalCpuEngine errorCpu) (base+392)
      (fun final => ∃ enteredData : MachineData,
        PutSliceAdvisedFullStart data enteredData final.data base counter initial) 8 ⟨enteredData,base+235⟩ := by
    apply put_slice_full_buffer_entry_exec (optionalCpuEngine errorCpu) error_scalar_executor enteredData
      base (base+392) 0 _ code (by
        intro offset listed
        have bounded : offset<392 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
          omega
        exact relative_pc_ne base offset 392 (by omega) (by decide) (by omega)) countWord
      (by rw [completed.length]; exact inputs.small)
      (by
        intro zero
        have empty := congrArg UInt64.toNat zero
        rw [completed.length] at empty
        change data.regs.rcx.toNat=0 at empty
        have positive := inputs.nonempty
        omega)
    intro current memory vectors registers
    exact runsWith_stop (optionalCpuEngine errorCpu) (base+392)
      (fun final => ∃ enteredData : MachineData,
        PutSliceAdvisedFullStart data enteredData final.data base counter initial)
      0 ⟨current,base+392⟩ rfl ⟨enteredData,completed,memory,vectors,registers⟩
  exact advice_cpu_block_world (base+392) _ 8 ⟨enteredData,base+235⟩ ⟨initial,none⟩ rfl native

/-- The full represented pending buffer survives maintenance and every guard before its flush. -/
theorem PutSliceAdvisedFullStart.pending_bytes
    {retained owned data entered current base stop bytes pending counter initial}
    (start : PutSliceAdvisedFullStart data entered current base counter initial)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter) :
    BytesAt current.dmem (base+2119808).toBitVec pending.toList := by
  rw [start.memory]
  exact start.entered.buffered_pending_bytes inputs

/-- Actual original resources supply every argument to the established complete inline flush. -/
theorem PutSliceAdvisedFullStart.inline_resources
    {retained owned data entered current base stop bytes pending counter initial}
    (start : PutSliceAdvisedFullStart data entered current base counter initial)
    (inputs : PutSliceAdvisedBufferedInputs retained owned data base stop bytes pending counter)
    (full : pending.size=65536)
    (admission : ∀ current : MachineData, ∀ output : OutputWorld, ∀ offset : Nat, offset∈[419,751] →
      ∃ input : Input OutputWorld,
        input.state=⟨current,base+Int64.ofNat offset⟩ ∧ input.pending=output ∧ Admitted input) :
    PutSliceInlineResources current base pending := by
  refine ⟨?_,start.pending_bytes inputs,full,admission⟩
  rw [start.memory]
  exact start.entered.code_preserved owned inputs.code inputs.codeOwned inputs.separate

end Mochi.Machine.Mread
