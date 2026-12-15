import MochiMread.ChunkAdviceOne

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- The actual finite mapping-table loop visits each remaining descriptor and reaches its real counter reset. -/
theorem put_slice_chunk_advice_loop_world (data current : MachineData) (base : Int64)
    (world : OutputWorld) (count index : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (maps : PutSliceAdviceMaps data.dmem base count)
    (live : index<count) (loop : PutSliceChunkAdviceLoop data base index current)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+593⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine
      (fun final => final.cpu.pc=base+608 ∧
        PutSliceChunkAdviceLoop data base count final.cpu.data ∧ final.world=⟨world,none⟩)
      ⟨⟨current,base+576⟩,⟨world,none⟩⟩ := by
  have descend : ∀ remaining index (current : MachineData), index+remaining=count →
      0<remaining → PutSliceChunkAdviceLoop data base index current →
      Eventually adviceMachine
        (fun final => final.cpu.pc=base+608 ∧
          PutSliceChunkAdviceLoop data base count final.cpu.data ∧ final.world=⟨world,none⟩)
        ⟨⟨current,base+576⟩,⟨world,none⟩⟩ := by
    intro remaining
    induction remaining with
    | zero =>
      intro index current total positive invariant
      omega
    | succ remaining induction =>
      intro index current total positive invariant
      have active : index<count := by omega
      have visit := put_slice_chunk_advice_one_world data current base world count index code maps active invariant admission
      apply eventually_trans adviceMachine _ _ _ visit
      rintro ⟨⟨advanced,pc⟩,output⟩ ⟨position,nextLoop,sameWorld⟩
      change output=⟨world,none⟩ at sameWorld
      subst output
      by_cases continues : index+1<count
      · have location : pc=base+576 := by simpa only [continues,↓reduceIte] using position
        subst pc
        exact induction (index+1) advanced (by omega) (by omega) nextLoop
      · have location : pc=base+608 := by simpa only [continues,↓reduceIte] using position
        subst pc
        have last : index+1=count := by omega
        refine Eventually.done _ ⟨rfl,?_,rfl⟩
        simpa only [last] using nextLoop
  exact descend (count-index) index current (by omega) (by omega) loop

/-- Every finite prefix of the actual mapping-advice loop is safe. -/
theorem put_slice_chunk_advice_loop_safe (data current : MachineData) (base : Int64)
    (world : OutputWorld) (count index : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (maps : PutSliceAdviceMaps data.dmem base count)
    (live : index<count) (loop : PutSliceChunkAdviceLoop data base index current)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+593⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine
      (fun final => final.cpu.pc=base+608 ∧
        PutSliceChunkAdviceLoop data base count final.cpu.data ∧ final.world=⟨world,none⟩)
      steps ⟨⟨current,base+576⟩,⟨world,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_chunk_advice_loop_world data current base world count index code maps live loop admission)

/-- The complete native advice-loop result is inhabited. -/
theorem put_slice_chunk_advice_loop_witness (data current : MachineData) (base : Int64)
    (world : OutputWorld) (count index : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (maps : PutSliceAdviceMaps data.dmem base count)
    (live : index<count) (loop : PutSliceChunkAdviceLoop data base index current)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+593⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final : WorldState ProcessWorld, final.cpu.pc=base+608 ∧
      PutSliceChunkAdviceLoop data base count final.cpu.data ∧ final.world=⟨world,none⟩ :=
  advice_eventually_witness _ _
    (put_slice_chunk_advice_loop_world data current base world count index code maps live loop admission)

end Mochi.Machine.Mread
