import MochiMread.WideOutputAgreement
import MochiMread.ChunkOutputFinish

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- Every actual pending-buffer write loop terminates through decreasing positive partial writes or its native error exit. -/
theorem put_slice_chunk_output_loop_world (caller : MachineData) (initial : OutputWorld)
    (payload : ByteArray) (base : Int64) (resources : PutSliceChunkOutputResources caller base payload) :
    ∀ remaining done (state : WorldState ProcessWorld), 0<remaining →
      PutSliceChunkOutputLoop caller initial payload base done remaining state →
      Eventually wideOutputMachine (PutSliceChunkOutputResult caller initial payload base) state := by
  intro remaining
  induction remaining using Nat.strongRecOn with
  | ind remaining induction =>
    rintro done ⟨⟨current,pc⟩,⟨output,status⟩⟩ positive loop
    have position := loop.atCall
    change pc=base+509 at position
    subst pc
    have alive := loop.live
    change status=none at alive
    subst status
    have code : BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
      rw [loop.frame.memory]
      exact resources.code
    have sentBound : done ≤ payload.size := by have total := loop.total; omega
    apply step_cps
    refine wide_output_write_step_at current (base+509) ⟨output,none⟩ _ rfl
      (put_slice_chunk_syscall_fetch_509 _ base code) loop.number
      (resources.admission current output 509 (by decide)) ?_
    rintro ⟨inputCpu,flags,config,pending⟩ sameCpu samePending mode outcome transition
    change inputCpu=⟨current,base+509⟩ at sameCpu
    subst inputCpu
    change pending=output at samePending
    subst pending
    cases transition with
    | exitGroup callNumber =>
      have impossible : (1 : UInt64)=231 := loop.number.symm.trans callNumber
      exact False.elim ((by decide : (1 : UInt64) ≠ 231) impossible)
    | writeError errno rcx r11 flags callNumber valid =>
      let after := finish current (.error errno) rcx r11 flags
      have afterCode : BytesAt after.dmem base.toBitVec readerPutSliceBytes := code
      have amount : (Return.error errno).word.toNat=2^64-errno :=
        (return_range (.error errno) valid).2.1
      have bad : after.regs.rax.toNat=0 ∨ 2^63 ≤ after.regs.rax.toNat := by
        change (Return.error errno).word.toNat=0 ∨ 2^63 ≤ (Return.error errno).word.toNat
        rw [amount]
        exact Or.inr (by omega)
      change Eventually wideOutputMachine (PutSliceChunkOutputResult caller initial payload base)
        ⟨⟨after,(base+509)+2⟩,⟨output,none⟩⟩
      simp only [Int64.add_assoc,show (509+2 : Int64)=511 by rfl]
      exact put_slice_chunk_output_failure_world caller initial payload base resources after output done
        afterCode bad sentBound loop.stdout loop.stderr
    | writeSuccess fd chunk rcx r11 flags callNumber descriptor descriptorValid count bound user bytes =>
      have one : fd=1 := by
        rw [loop.descriptor] at descriptor
        change 1=fd at descriptor
        exact descriptor.symm
      subst fd
      have fitsCount : chunk.size ≤ remaining := by simpa only [loop.count] using count
      have fits : done+chunk.size ≤ payload.size := by have total := loop.total; omega
      have small : chunk.size < 2^63 := by omega
      have valid : (Return.success chunk.size).Valid := small
      let after := finish current (.success chunk.size) rcx r11 flags
      have amount : after.regs.rax.toNat=chunk.size :=
        (return_range (.success chunk.size) valid).2.1
      have afterCount : after.regs.rdx.toNat=remaining := loop.count
      have afterDescriptor : after.regs.rdi=1 := loop.descriptor
      have afterR8 : after.regs.r8=caller.regs.r8 := loop.r8
      have afterR9 : after.regs.r9=caller.regs.r9 := loop.r9
      have afterRemaining : after.regs.r10.toNat=remaining := loop.remainingCount
      have afterFrame : WordFrame caller after :=
        syscall_word_frame caller current after (.success chunk.size) loop.frame ⟨rcx,r11,flags,rfl⟩
      have afterCode : BytesAt after.dmem base.toBitVec readerPutSliceBytes := code
      have chunkRead : BytesAt caller.dmem
          (caller.regs.rsi.toBitVec+BitVec.ofNat 64 done) chunk.toList := by
        change BytesAt current.dmem current.regs.rsi.toBitVec chunk.toList at bytes
        have memory : current.dmem=caller.dmem := loop.frame.memory
        have pointer : current.regs.rsi=UInt64.ofBitVec
            (caller.regs.rsi.toBitVec+BitVec.ofNat 64 done) := loop.pointer
        simpa only [memory,pointer] using bytes
      have piece := flush_chunk_prefix caller.dmem caller.regs.rsi.toBitVec payload chunk done
        fits resources.payloadRead chunkRead
      have stdout : (emit 1 output chunk).stdout.toList=
          initial.stdout.toList ++ payload.toList.take (done+chunk.size) := by
        change (output.stdout ++ chunk).toList=initial.stdout.toList ++ payload.toList.take (done+chunk.size)
        exact flush_trace_append initial.stdout payload output.stdout chunk done loop.stdout piece
      have stderr : (emit 1 output chunk).stderr=initial.stderr := loop.stderr
      have descriptorOne : current.regs.rdi.toNat % 2^32=1 := by
        change current.regs.rdi.toNat % 2^32=1 at one
        exact one
      simp only [completeKernel,descriptorOne] 
      change Eventually wideOutputMachine (PutSliceChunkOutputResult caller initial payload base)
        ⟨⟨after,(base+509)+2⟩,⟨emit 1 output chunk,none⟩⟩
      simp only [Int64.add_assoc,show (509+2 : Int64)=511 by rfl]
      by_cases empty : chunk.size=0
      · have bad : after.regs.rax.toNat=0 ∨ 2^63 ≤ after.regs.rax.toNat := Or.inl (amount.trans empty)
        exact put_slice_chunk_output_failure_world caller initial payload base resources after (emit 1 output chunk)
          (done+chunk.size) afterCode bad fits stdout stderr
      · have writtenPositive : 0 < chunk.size := by omega
        have nativePositive : 0 < after.regs.rax.toNat := by rw [amount]; exact writtenPositive
        have nativeSigned : after.regs.rax.toNat < 2^63 := by rw [amount]; exact small
        by_cases lastChunk : chunk.size=remaining
        · have allWritten : after.regs.rax=after.regs.r10 := by
            apply UInt64.toNat_inj.mp
            rw [amount,afterRemaining,lastChunk]
          have total : done+chunk.size=payload.size := by have count := loop.total; omega
          have taken : payload.toList.take payload.size=payload.toList := by
            rw [←Mochi.Impl.BA.length_toList payload,List.take_length]
          rw [total,taken] at stdout
          exact put_slice_chunk_output_finish_world caller initial payload base resources after (emit 1 output chunk)
            afterFrame afterR8 afterR9 afterDescriptor nativePositive nativeSigned allWritten
            (by
              have oldPointer : after.regs.rsi=UInt64.ofBitVec
                  (caller.regs.rsi.toBitVec+BitVec.ofNat 64 done) := loop.pointer
              rw [oldPointer]
              have advanced := flush_pointer_advance (UInt64.ofBitVec caller.regs.rsi.toBitVec) after.regs.rax done
              simpa only [amount,total] using advanced)
            stdout stderr
        · have shortWrite : after.regs.rax.toNat < after.regs.r10.toNat := by
            rw [amount,afterRemaining]
            omega
          let nextPost := fun state : MachineState =>
            state.data.dmem=after.dmem ∧ state.data.zmms=after.zmms ∧
              state.data.regs=
                {after.regs with
                  rax := 1
                  rdi := 1
                  rsi := after.regs.rsi+after.regs.rax
                  r10 := after.regs.r10-after.regs.rax
                  rdx := after.regs.r10-after.regs.rax}
          have advanced : runsWith (optionalCpuEngine kernelCpu) (base+509) nextPost 8 ⟨after,base+511⟩ := by
            apply put_slice_chunk_output_partial_response_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
              after base (base+509) 0 nextPost afterCode (by
                intro offset member
                have small : offset < 837 := by
                  simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
                  omega
                have different : offset ≠ 509 := by
                  simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
                  omega
                exact relative_pc_ne base offset 509 (by omega) (by decide) different)
              nativePositive nativeSigned shortWrite
            intro next memory vectors registers
            simp only [runsWith,↓reduceIte]
            exact ⟨memory,vectors,registers⟩
          have reached := runsWith_wide_output_world (base+509) nextPost 8 ⟨after,base+511⟩
            ⟨emit 1 output chunk,none⟩ rfl advanced
          apply eventually_trans wideOutputMachine _ _ _ reached
          rintro ⟨⟨next,pc⟩,nextWorld⟩ ⟨position,facts,sameWorld⟩
          change pc=base+509 at position
          subst pc
          change nextWorld=⟨emit 1 output chunk,none⟩ at sameWorld
          subst nextWorld
          change next.dmem=after.dmem ∧ next.zmms=after.zmms ∧ next.regs=
            {after.regs with
              rax := 1
              rdi := 1
              rsi := after.regs.rsi+after.regs.rax
              r10 := after.regs.r10-after.regs.rax
              rdx := after.regs.r10-after.regs.rax} at facts
          obtain ⟨nextMemory,nextVectors,nextRegisters⟩ := facts
          have nextFrame : WordFrame caller next :=
            ⟨nextMemory.trans afterFrame.memory,nextVectors.trans afterFrame.vectors,
              by simpa only [nextRegisters] using afterFrame.stack,
              by simpa only [nextRegisters] using afterFrame.rbx,
              by simpa only [nextRegisters] using afterFrame.rbp,
              by simpa only [nextRegisters] using afterFrame.r12,
              by simpa only [nextRegisters] using afterFrame.r13,
              by simpa only [nextRegisters] using afterFrame.r14,
              by simpa only [nextRegisters] using afterFrame.r15⟩
          have nextNumber : next.regs.rax=1 := by rw [nextRegisters]
          have nextDescriptor : next.regs.rdi=1 := by rw [nextRegisters]
          have progress := flush_remaining_progress after.regs.r10 after.regs.rax nativePositive (by
            rw [amount,afterRemaining]
            exact fitsCount)
          have nextCount : next.regs.rdx.toNat=remaining-chunk.size := by
            rw [nextRegisters,progress.1,afterRemaining,amount]
          have oldPointer : after.regs.rsi=UInt64.ofBitVec
              (caller.regs.rsi.toBitVec+BitVec.ofNat 64 done) := loop.pointer
          have nextPointer : next.regs.rsi=UInt64.ofBitVec
              (caller.regs.rsi.toBitVec+BitVec.ofNat 64 (done+chunk.size)) := by
            rw [nextRegisters,oldPointer]
            simpa only [amount] using flush_pointer_advance (UInt64.ofBitVec caller.regs.rsi.toBitVec) after.regs.rax done
          apply induction (remaining-chunk.size) (by omega) (done+chunk.size)
            ⟨⟨next,base+509⟩,⟨emit 1 output chunk,none⟩⟩ (by omega)
          refine ⟨rfl,nextFrame,?_,?_,?_,nextNumber,nextDescriptor,nextCount,nextPointer,?_,rfl,stdout,stderr⟩
          · simpa only [nextRegisters] using afterR8
          · simpa only [nextRegisters] using afterR9
          · rw [nextRegisters,progress.1,afterRemaining,amount]
          · have total := loop.total
            omega


end Mochi.Machine.Mread
