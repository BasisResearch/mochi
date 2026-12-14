import MochiMread.ErrorFixedResult

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real flush CALL, first-pointer move, fitting diagnostic CALL, newline and stderr loop all compose. -/
theorem die3_fixed_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (text : List UInt8) (initial : OutputWorld)
    (inputs : ErrorFixedInputs owned data base payload text) :
    Eventually errorMachine (ErrorFixedResult data initial payload text)
      ⟨⟨data,base+15⟩,⟨initial,none⟩⟩ := by
  have called := die3_flush_call_world (ErrorBufferOwned owned base) data base payload initial inputs.flush
  apply eventually_trans errorMachine _ _ _ called
  rintro ⟨⟨flushed,pc⟩,⟨output,status⟩⟩ result
  rcases result.1 with finished | failed
  · obtain ⟨position,live,stdout,stderr,⟨value,returned⟩,vectors,count⟩ := finished
    change pc=base+20 at position
    subst pc
    change status=none at live
    subst status
    have pointer : flushed.regs.r8=data.regs.r8 := result.2 rfl
    have saved := error_call_return_frame (ErrorBufferOwned owned base) data (base+20) value
      ⟨flushed,base+20⟩ inputs.flush.callSeparate returned vectors
    have code : BytesAt flushed.dmem base.toBitVec readerDie3Bytes :=
      bytesAt_frame saved.memory (fun i bounded => Or.inl (inputs.codeOwned i bounded)) inputs.flush.code
    have countAddress : ((base+Int64.ofInt (-832))+2121888).toBitVec=(base+2121056).toBitVec := by
      simp only [Int64.add_assoc]
      rfl
    rw [countAddress] at count
    let post := fun state : MachineState => state.data.dmem=flushed.dmem ∧
      state.data.zmms=flushed.zmms ∧ state.data.regs={flushed.regs with rdi := flushed.regs.r8}
    have moved : runsWith (optionalCpuEngine errorCpu) (base+23) post 1 ⟨flushed,base+20⟩ := by
      apply die3_first_message_exec _ error_scalar_executor flushed base (base+23) 0 post code
        (relative_pc_ne base 20 23 (by decide) (by decide) (by decide))
      intro current memory sameVectors registers
      simp only [runsWith,↓reduceIte]
      exact ⟨memory,sameVectors,registers⟩
    have reached := error_cpu_block_world _ _ 1 _ ⟨output,none⟩ rfl moved
    apply eventually_trans errorMachine _ _ _ reached
    rintro ⟨⟨ready,nextPC⟩,world⟩ ⟨position,facts,sameWorld⟩
    change nextPC=base+23 at position
    subst nextPC
    change world=⟨output,none⟩ at sameWorld
    subst world
    change ready.dmem=flushed.dmem ∧ ready.zmms=flushed.zmms ∧
      ready.regs={flushed.regs with rdi := flushed.regs.r8} at facts
    obtain ⟨memory,sameVectors,registers⟩ := facts
    obtain ⟨readyInputs,savedStatus⟩ := die3_flush_string_inputs owned data flushed ready base payload text
      inputs value returned vectors pointer count memory registers
    have completed := die3_string_write_world owned ready base text output readyInputs
    apply eventually_weaken errorMachine _ _ _ ?_ completed
    intro final outcome
    have original : ErrorTextWriteResult data output text final := by
      simpa only [ErrorTextWriteResult,die3ExitStatus,savedStatus] using outcome
    exact error_fixed_text_result data initial output payload text final stdout stderr original
  · exact .done _ (Or.inr (Or.inr failed))

end Mochi.Machine.Mread
