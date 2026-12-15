import MochiMread.ChunkTickWorld
import MochiMread.ChunkAdvance

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- Both maintenance outcomes followed by the actual outer cursor advance. -/
structure PutSliceChunkContinued (data : MachineData) (base : Int64) (counter : UInt64)
    (world : OutputWorld) (final : WorldState ProcessWorld) : Prop where
  continuation : final.cpu.pc=base+
    (if data.regs.r9.toBitVec-data.regs.r12.toBitVec=0#64 then 631 else 475)
  frame : PutSliceChunkAdviceFrame
    {data with
      dmem := Mem.storeInt data.dmem (base+2119552).toBitVec 8
        (if (data.regs.r12+counter).toNat≤262143 then (data.regs.r12+counter).toBitVec.toInt else 0)
      regs := {data.regs with r8 := data.regs.r8+data.regs.r12,r9 := data.regs.r9-data.regs.r12}}
    final.cpu.data
  counter : Mem.loadInt final.cpu.data.dmem (base+2119552).toBitVec 8=
    some (if (data.regs.r12+counter).toNat≤262143 then ((data.regs.r12+counter).toNat : Int) else 0)
  output : final.world=⟨world,none⟩

/-- The entire native per-chunk maintenance and outer-loop branch preserve exact physical state. -/
theorem put_slice_chunk_tick_advance_world (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int))
    (maps : PutSliceAdviceMaps
      (Mem.storeInt data.dmem (base+2119552).toBitVec 8 (data.regs.r12+counter).toBitVec.toInt) base count)
    (zero : data.regs.r10=0)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+593⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (PutSliceChunkContinued data base counter world)
      ⟨⟨data,base+524⟩,⟨world,none⟩⟩ := by
  have maintained := put_slice_chunk_tick_complete_world data base counter world count code counterWord maps zero admission
  apply eventually_trans adviceMachine _ _ _ maintained
  rintro ⟨⟨current,pc⟩,output⟩ completed
  have position := completed.continuation
  change pc=base+619 at position
  subst pc
  have sameWorld := completed.output
  change output=⟨world,none⟩ at sameWorld
  subst output
  have r8 := completed.frame.r8
  have r9 := completed.frame.r9
  have r12 := completed.frame.r12
  change current.regs.r8=data.regs.r8 at r8
  change current.regs.r9=data.regs.r9 at r9
  change current.regs.r12=data.regs.r12 at r12
  have codeAfter : BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
    rw [completed.frame.memory]
    intro index bounded
    exact (Mem.get?_storeInt_of_ne data.dmem (base+2119552).toBitVec
      (base.toBitVec+BitVec.ofNat 64 index) 8 _
      (fun slot inside => put_slice_counter_code_disjoint base index slot
        (by simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded) inside)).trans
      (code index bounded)
  let target : Int64 := if data.regs.r9.toBitVec-data.regs.r12.toBitVec=0#64 then 631 else 475
  let post := fun state : MachineState => state.data.dmem=current.dmem ∧
    state.data.zmms=current.zmms ∧
    state.data.regs={current.regs with r8 := current.regs.r8+current.regs.r12,r9 := current.regs.r9-current.regs.r12}
  have native : runsWith (optionalCpuEngine errorCpu) (base+target) post 3 ⟨current,base+619⟩ := by
    apply put_slice_chunk_advance_exec (optionalCpuEngine errorCpu) error_scalar_executor current base (base+target)
      0 post codeAfter (by
        intro offset listed
        have both : offset≠631 ∧ offset≠475 ∧ offset<837 := by
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
          omega
        dsimp [target]
        split
        · exact relative_pc_ne base offset 631 (by omega) (by decide) both.1
        · exact relative_pc_ne base offset 475 (by omega) (by decide) both.2.1)
    intro next memory vectors registers
    simp only [r9,r12]
    exact runsWith_stop _ _ post 0 _ rfl ⟨memory,vectors,registers⟩
  have advanced := advice_cpu_block_world (base+target) post 3 ⟨current,base+619⟩ ⟨world,none⟩ rfl native
  apply eventually_weaken adviceMachine _ _ _ ?_ advanced
  rintro final ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  refine ⟨position,?_,?_,sameWorld⟩
  · refine ⟨memory.trans completed.frame.memory,vectors.trans completed.frame.vectors,?_,?_,?_,?_,?_,?_⟩
    · simpa only [registers] using completed.frame.stack
    · simpa only [registers,r8,r12] using r8
    · simpa only [registers,r9,r12] using r9
    · simpa only [registers] using r12
    · simpa only [registers] using completed.frame.r14
    · simpa only [registers] using completed.frame.r15
  · rw [memory]
    exact completed.counter

end Mochi.Machine.Mread
