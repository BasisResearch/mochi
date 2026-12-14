import MochiMread.FlushR8Loop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The whole native flush retains its original contract and preserves R8 on every return. -/
theorem flush_r8_complete_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64)
    (resources : FlushResources owned caller base stop payload) :
    Eventually outputMachine (FlushR8Result owned caller base stop initial payload)
      ⟨⟨caller,base⟩,⟨initial,none⟩⟩ := by
  by_cases empty : payload.size=0
  · have count : Mem.loadInt caller.dmem (base+2121888).toBitVec 8=some 0 := by
      simpa only [empty,show ((0 : Nat) : Int)=0 by rfl] using resources.countWord
    have raw := flush_empty_r8_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor owned caller base stop
      resources.code resources.codeOwned resources.stackOwned resources.disjoint
      (fun offset member => resources.outside offset (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega)) count resources.returnWord
    have reached := runsWith_output_world stop _ 5 ⟨caller,base⟩ ⟨initial,none⟩ rfl raw
    apply eventually_weaken outputMachine _ _ _ ?_ reached
    rintro final ⟨position,⟨returned,r8⟩,sameWorld⟩
    have frame : WordFrame caller caller := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have result := flush_return_frame owned caller caller base caller.regs.rax final.cpu
      frame returned resources.disjoint
    refine ⟨Or.inl ?_,fun _ => r8⟩
    refine ⟨position,?_,?_,?_,⟨caller.regs.rax.toUInt8,result.1⟩,result.2.1,result.2.2⟩
    · rw [sameWorld]
    · have noBytes : payload.toList=[] := by
        apply List.eq_nil_iff_length_eq_zero.mpr
        simpa only [Mochi.Impl.BA.length_toList] using empty
      rw [sameWorld,noBytes,List.append_nil]
    · rw [sameWorld]
  · have positive : 0 < payload.size := by omega
    let length : UInt64 := payload.size.toUInt64
    have lengthNat : length.toNat=payload.size := by
      apply Nat.mod_eq_of_lt
      have limit := resources.limit
      omega
    let nextPost := fun state : MachineState =>
      state.data.dmem=caller.dmem ∧ state.data.zmms=caller.zmms ∧
        state.data.regs=
          {caller.regs with
            rax := 1
            rdi := 1
            rsi := UInt64.ofBitVec (base+2121920).toBitVec
            rdx := length}
    have prepared : runsWith (optionalCpuEngine kernelCpu) (base+43) nextPost 7 ⟨caller,base⟩ := by
      apply flush_nonempty_entry_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
        caller base (base+43) length 0 nextPost resources.code (by
          intro offset member
          have bounded : offset < 84 := by
            simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
            omega
          have different : offset ≠ 43 := by
            simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
            omega
          exact relative_pc_ne base offset 43 (by omega) (by decide) different)
        (by rw [lengthNat]; exact positive)
        (by simpa only [lengthNat] using resources.countWord)
      intro current memory vectors registers
      simp only [runsWith,↓reduceIte]
      exact ⟨memory,vectors,registers⟩
    have reached := runsWith_output_world (base+43) nextPost 7 ⟨caller,base⟩ ⟨initial,none⟩ rfl prepared
    apply eventually_trans outputMachine _ _ _ reached
    rintro ⟨⟨current,pc⟩,world⟩ ⟨position,facts,sameWorld⟩
    change pc=base+43 at position
    subst pc
    change world=⟨initial,none⟩ at sameWorld
    subst world
    change current.dmem=caller.dmem ∧ current.zmms=caller.zmms ∧ current.regs=
      {caller.regs with
        rax := 1
        rdi := 1
        rsi := UInt64.ofBitVec (base+2121920).toBitVec
        rdx := length} at facts
    obtain ⟨memory,vectors,registers⟩ := facts
    apply flush_r8_loop_world owned caller initial payload base stop resources payload.size 0
      ⟨⟨current,base+43⟩,⟨initial,none⟩⟩ positive
    · refine ⟨rfl,?_,?_,?_,?_,?_,by omega,rfl,?_,rfl⟩
      · exact ⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
          by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
      · rw [registers]
      · rw [registers]
      · simpa only [registers] using lengthNat
      · simp only [registers,BitVec.add_zero]
      · simp only [List.take_zero,List.append_nil]
    · rw [registers]


/-- The stronger native flush composes in the existing error-helper world. -/
theorem flush_r8_error_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64)
    (resources : FlushResources owned caller base stop payload) :
    Eventually errorMachine (FlushR8Result owned caller base stop initial payload)
      ⟨⟨caller,base⟩,⟨initial,none⟩⟩ :=
  error_output_eventually _ _ (flush_r8_complete_world owned caller initial payload base stop resources)

end Mochi.Machine.Mread
