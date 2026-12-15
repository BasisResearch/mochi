import MochiMread.AdviceTick
import MochiMread.AdviceMemory
import MochiMmap.StoreWord

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The actual counter prefix and optional advice preserve live values and choose the exact final touched word. -/
structure PutSliceTickComplete (data : MachineData) (base : Int64) (counter : UInt64)
    (world : OutputWorld) (final : WorldState ProcessWorld) : Prop where
  continuation : final.cpu.pc=base+235
  frame : PutSliceAdviceFrame
    {data with
      dmem := Mem.storeInt data.dmem (base+2119552).toBitVec 8
        (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toBitVec.toInt else 0)}
    final.cpu.data
  counter : Mem.loadInt final.cpu.data.dmem (base+2119552).toBitVec 8=
    some (if (data.regs.rcx+counter).toNat≤262143 then ((data.regs.rcx+counter).toNat : Int) else 0)
  output : final.world=⟨world,none⟩

/-- Both actual tick branches terminate, including the complete cache-advice loop when the bound is crossed. -/
theorem put_slice_tick_complete_world (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int))
    (maps : PutSliceAdviceMaps
      (Mem.storeInt data.dmem (base+2119552).toBitVec 8 (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (PutSliceTickComplete data base counter world)
      ⟨⟨data,base+128⟩,⟨world,none⟩⟩ := by
  let target : Int64 := if (data.regs.rcx+counter).toNat≤262143 then 235 else 153
  let post := fun state : MachineState =>
    state.data.dmem=Mem.storeInt data.dmem (base+2119552).toBitVec 8 (data.regs.rcx+counter).toBitVec.toInt ∧
      state.data.zmms=data.zmms ∧ state.data.regs={data.regs with rax := data.regs.rcx+counter}
  have native : runsWith (optionalCpuEngine errorCpu) (base+target) post 5 ⟨data,base+128⟩ := by
    apply put_slice_tick_dispatch_exec (optionalCpuEngine errorCpu) error_scalar_executor
      data base (base+target) counter 0 post code
    · intro offset member
      have bounded : offset<153 := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      have possible : target=235 ∨ target=153 := by dsimp [target]; split <;> simp
      rcases possible with skipped | active
      · rw [skipped]
        exact relative_pc_ne base offset 235 (by omega) (by decide) (by omega)
      · rw [active]
        exact relative_pc_ne base offset 153 (by omega) (by decide) (by omega)
    · exact counterWord
    · intro pointed memory vectors registers
      exact runsWith_stop (optionalCpuEngine errorCpu) (base+target) post 0
        ⟨pointed,base+target⟩ rfl ⟨memory,vectors,registers⟩
  have entered := advice_cpu_block_world (base+target) post 5 ⟨data,base+128⟩ ⟨world,none⟩ rfl native
  apply eventually_trans adviceMachine _ _ _ entered
  rintro ⟨⟨pointed,pc⟩,output⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
  change output=⟨world,none⟩ at sameWorld
  subst output
  have currentWord : Mem.loadInt pointed.dmem (base+2119552).toBitVec 8=
      some ((data.regs.rcx+counter).toNat : Int) := by
    rw [memory]
    exact load_stored_u64 data.dmem (base+2119552).toBitVec (data.regs.rcx+counter).toBitVec
  by_cases small : (data.regs.rcx+counter).toNat≤262143
  · have location : pc=base+235 := by simpa only [target,small,↓reduceIte] using position
    subst pc
    apply Eventually.done
    refine ⟨rfl,?_,?_,rfl⟩
    · refine ⟨?_,vectors,?_,?_,?_,?_,?_⟩
      · simpa only [small,↓reduceIte] using memory
      all_goals rw [registers]
    · simpa only [small,↓reduceIte] using currentWord
  · have location : pc=base+153 := by simpa only [target,small,↓reduceIte] using position
    subst pc
    have currentCode : BytesAt pointed.dmem base.toBitVec readerPutSliceBytes := by
      rw [memory]
      intro index bounded
      exact (Mem.get?_storeInt_of_ne data.dmem (base+2119552).toBitVec
        (base.toBitVec+BitVec.ofNat 64 index) 8 (data.regs.rcx+counter).toBitVec.toInt
        (fun slot inside => put_slice_counter_code_disjoint base index slot
          (by simpa only [show readerPutSliceBytes.length=837 by rfl] using bounded) inside)).trans
        (code index bounded)
    have currentMaps : PutSliceAdviceMaps pointed.dmem base count := by rw [memory]; exact maps
    have advised := put_slice_advice_complete_world pointed base world count
      ((data.regs.rcx+counter).toNat : Int) currentCode currentMaps currentWord admission
    apply eventually_weaken adviceMachine _ _ _ ?_ advised
    intro final completed
    have resetMemory : final.cpu.data.dmem=Mem.storeInt data.dmem (base+2119552).toBitVec 8 0 := by
      have after := completed.frame.frame.memory
      change final.cpu.data.dmem=Mem.storeInt pointed.dmem (base+2119552).toBitVec 8 0 at after
      rw [after,memory]
      exact Mem.storeBytes_storeBytes data.dmem (base+2119552).toBitVec
        (Int.toBytes 8 (data.regs.rcx+counter).toBitVec.toInt) (Int.toBytes 8 0)
        (by simp only [Int.toBytes_length])
    refine ⟨completed.continuation,?_,?_,completed.output⟩
    · refine ⟨?_,completed.frame.frame.vectors.trans vectors,?_,?_,?_,?_,?_⟩
      · simpa only [small,↓reduceIte] using resetMemory
      · calc
          final.cpu.data.regs.rsp=pointed.regs.rsp := completed.frame.frame.stack
          _=data.regs.rsp := by rw [registers]
      · calc
          final.cpu.data.regs.r8=pointed.regs.r8 := completed.frame.frame.r8
          _=data.regs.r8 := by rw [registers]
      · calc
          final.cpu.data.regs.r9=pointed.regs.r9 := completed.frame.frame.r9
          _=data.regs.r9 := by rw [registers]
      · calc
          final.cpu.data.regs.r14=pointed.regs.r14 := completed.frame.frame.r14
          _=data.regs.r14 := by rw [registers]
      · calc
          final.cpu.data.regs.r15=pointed.regs.r15 := completed.frame.frame.r15
          _=data.regs.r15 := by rw [registers]
    · simpa only [small,↓reduceIte] using completed.counter

/-- Every finite prefix of both native tick branches is safe. -/
theorem put_slice_tick_complete_safe (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int))
    (maps : PutSliceAdviceMaps
      (Mem.storeInt data.dmem (base+2119552).toBitVec 8 (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (PutSliceTickComplete data base counter world)
      steps ⟨⟨data,base+128⟩,⟨world,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_tick_complete_world data base counter world count code counterWord maps admission)

/-- The whole native tick prefix and optional advice have an inhabited final result. -/
theorem put_slice_tick_complete_witness (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int))
    (maps : PutSliceAdviceMaps
      (Mem.storeInt data.dmem (base+2119552).toBitVec 8 (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, PutSliceTickComplete data base counter world final :=
  advice_eventually_witness _ _
    (put_slice_tick_complete_world data base counter world count code counterWord maps admission)

/-- Every completed native tick restores the physical counter invariant. -/
theorem put_slice_tick_counter_bounded (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (final : WorldState ProcessWorld)
    (completed : PutSliceTickComplete data base counter world final) :
    ∃ next : UInt64, next.toNat≤262143 ∧
      Mem.loadInt final.cpu.data.dmem (base+2119552).toBitVec 8=some (next.toNat : Int) := by
  by_cases small : (data.regs.rcx+counter).toNat≤262143
  · refine ⟨data.regs.rcx+counter,small,?_⟩
    simpa only [small,↓reduceIte] using completed.counter
  · refine ⟨0,(by decide),?_⟩
    change Mem.loadInt final.cpu.data.dmem (base+2119552).toBitVec 8=some (0 : Int)
    exact completed.counter.trans (by rw [if_neg small])

end Mochi.Machine.Mread
