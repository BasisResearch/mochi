import MochiMread.AdviceBeginWorld
import MochiMread.AdviceLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real advice entry, empty-table branch, alignment and complete finite descriptor loop reach the counter store. -/
theorem put_slice_advice_through_world (data : MachineData) (base : Int64)
    (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (maps : PutSliceAdviceMaps data.dmem base count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine
      (fun final => final.cpu.pc=base+224 ∧
        PutSliceAdviceLoop data base count final.cpu.data ∧ final.world=⟨world,none⟩)
      ⟨⟨data,base+153⟩,⟨world,none⟩⟩ := by
  have entered := put_slice_advice_begin_world data base world count code maps
  apply eventually_trans adviceMachine _ _ _ entered
  rintro ⟨⟨ready,pc⟩,output⟩ ⟨position,loop,sameWorld⟩
  change output=⟨world,none⟩ at sameWorld
  subst output
  by_cases empty : count=0
  · have atStore : pc=base+224 := by simpa only [empty,↓reduceIte] using position
    subst pc
    refine Eventually.done _ ⟨rfl,?_,rfl⟩
    simpa only [empty] using loop
  · have atAlign : pc=base+178 := by simpa only [empty,↓reduceIte] using position
    subst pc
    have currentCode : BytesAt ready.dmem base.toBitVec readerPutSliceBytes := by
      rw [loop.frame.memory]
      exact code
    let post := fun state : MachineState => state.data=ready
    have aligned : runsWith (optionalCpuEngine errorCpu) (base+192) post 2 ⟨ready,base+178⟩ := by
      apply put_slice_advice_align_exec (optionalCpuEngine errorCpu) error_scalar_executor
        ready base (base+192) 0 post currentCode
        ⟨relative_pc_ne base 178 192 (by decide) (by decide) (by decide),
         relative_pc_ne base 181 192 (by decide) (by decide) (by decide)⟩
      simp only [runsWith,↓reduceIte]
      rfl
    have reached := advice_cpu_block_world (base+192) post 2 ⟨ready,base+178⟩ ⟨world,none⟩ rfl aligned
    apply eventually_trans adviceMachine _ _ _ reached
    rintro ⟨⟨aligned,pc⟩,output⟩ ⟨atLoop,sameData,sameWorld⟩
    change pc=base+192 at atLoop
    subst pc
    change aligned=ready at sameData
    subst aligned
    change output=⟨world,none⟩ at sameWorld
    subst output
    exact put_slice_advice_loop_world data ready base world count 0 code maps (by omega) loop admission

end Mochi.Machine.Mread
