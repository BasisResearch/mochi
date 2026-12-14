import MochiMread.FlushResult
import MochiMmap.PrefixSafety

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
attribute [local irreducible] runsWith

/-- Every nonempty retry terminates through real instructions and kernel replies.
Positive partial writes decrease the remaining count and retain the exact prefix. -/
theorem flush_loop_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64)
    (resources : FlushResources owned caller base stop payload) :
    ∀ remaining done (state : WorldState ProcessWorld), 0 < remaining →
      FlushLoop caller initial payload base done remaining state →
      Eventually outputMachine (FlushResult owned caller base stop initial payload) state := by
  intro remaining
  induction remaining using Nat.strongRecOn with
  | ind remaining induction =>
    rintro done ⟨⟨current,pc⟩,⟨output,status⟩⟩ positive loop
    have position := loop.atCall
    change pc=base+43 at position
    subst pc
    have alive := loop.live
    change status=none at alive
    subst status
    have code : BytesAt current.dmem base.toBitVec flushBytes := by
      rw [loop.frame.memory]
      exact resources.code
    have sentBound : done ≤ payload.size := by have total := loop.total; omega
    apply step_cps
    refine output_write_step current base ⟨output,none⟩ _ rfl code loop.number
      (resources.admission current output 43 (by decide)) ?_
    rintro ⟨inputCpu,flags,config,pending⟩ sameCpu samePending mode outcome transition
    change inputCpu=⟨current,base+43⟩ at sameCpu
    subst inputCpu
    change pending=output at samePending
    subst pending
    cases transition with
    | exitGroup callNumber =>
      have impossible : (1 : UInt64)=231 := loop.number.symm.trans callNumber
      exact False.elim ((by decide : (1 : UInt64) ≠ 231) impossible)
    | writeError errno rcx r11 flags callNumber valid =>
      let after := finish current (.error errno) rcx r11 flags
      have afterCode : BytesAt after.dmem base.toBitVec flushBytes := code
      have amount : (Return.error errno).word.toNat=2^64-errno :=
        (return_range (.error errno) valid).2.1
      have bad : after.regs.rax.toNat=0 ∨ 2^63 ≤ after.regs.rax.toNat := by
        change (Return.error errno).word.toNat=0 ∨ 2^63 ≤ (Return.error errno).word.toNat
        rw [amount]
        exact Or.inr (by omega)
      change Eventually outputMachine (FlushResult owned caller base stop initial payload)
        ⟨⟨after,(base+43)+2⟩,⟨output,none⟩⟩
      simp only [Int64.add_assoc,show (43+2 : Int64)=45 by rfl]
      exact FlushResources.failure owned caller initial payload base stop resources after output done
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
      have afterFrame : WordFrame caller after :=
        syscall_word_frame caller current after (.success chunk.size) loop.frame ⟨rcx,r11,flags,rfl⟩
      have afterCode : BytesAt after.dmem base.toBitVec flushBytes := code
      have chunkRead : BytesAt caller.dmem
          ((base+2121920).toBitVec+BitVec.ofNat 64 done) chunk.toList := by
        change BytesAt current.dmem current.regs.rsi.toBitVec chunk.toList at bytes
        have memory : current.dmem=caller.dmem := loop.frame.memory
        have pointer : current.regs.rsi=UInt64.ofBitVec
            ((base+2121920).toBitVec+BitVec.ofNat 64 done) := loop.pointer
        simpa only [memory,pointer] using bytes
      have piece := flush_chunk_prefix caller.dmem (base+2121920).toBitVec payload chunk done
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
      change Eventually outputMachine (FlushResult owned caller base stop initial payload)
        ⟨⟨after,(base+43)+2⟩,⟨emit 1 output chunk,none⟩⟩
      simp only [Int64.add_assoc,show (43+2 : Int64)=45 by rfl]
      by_cases empty : chunk.size=0
      · have bad : after.regs.rax.toNat=0 ∨ 2^63 ≤ after.regs.rax.toNat := Or.inl (amount.trans empty)
        exact FlushResources.failure owned caller initial payload base stop resources after (emit 1 output chunk)
          (done+chunk.size) afterCode bad fits stdout stderr
      · have writtenPositive : 0 < chunk.size := by omega
        have nativePositive : 0 < after.regs.rax.toNat := by rw [amount]; exact writtenPositive
        have nativeSigned : after.regs.rax.toNat < 2^63 := by rw [amount]; exact small
        by_cases lastChunk : chunk.size=remaining
        · have allWritten : after.regs.rax=after.regs.rdx := by
            apply UInt64.toNat_inj.mp
            rw [amount,afterCount,lastChunk]
          have total : done+chunk.size=payload.size := by have count := loop.total; omega
          have taken : payload.toList.take payload.size=payload.toList := by
            rw [←Mochi.Impl.BA.length_toList payload,List.take_length]
          rw [total,taken] at stdout
          exact FlushResources.finish owned caller initial payload base stop resources after (emit 1 output chunk)
            afterFrame nativePositive nativeSigned allWritten stdout stderr
        · have shortWrite : after.regs.rax.toNat < after.regs.rdx.toNat := by
            rw [amount,afterCount]
            omega
          let nextPost := fun state : MachineState =>
            state.data.dmem=after.dmem ∧ state.data.zmms=after.zmms ∧
              state.data.regs=
                {after.regs with
                  rax := after.regs.rdi
                  rsi := after.regs.rsi+after.regs.rax
                  rdx := after.regs.rdx-after.regs.rax}
          have advanced : runsWith (optionalCpuEngine kernelCpu) (base+43) nextPost 6 ⟨after,base+45⟩ := by
            apply flush_partial_response_exec (optionalCpuEngine kernelCpu) kernel_scalar_executor
              after base (base+43) 0 nextPost afterCode (by
                intro offset member
                have small : offset < 84 := by
                  simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
                  omega
                have different : offset ≠ 43 := by
                  simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
                  omega
                exact relative_pc_ne base offset 43 (by omega) (by decide) different)
              nativePositive nativeSigned shortWrite
            intro next memory vectors registers
            simp only [runsWith,↓reduceIte]
            exact ⟨memory,vectors,registers⟩
          have reached := runsWith_output_world (base+43) nextPost 6 ⟨after,base+45⟩
            ⟨emit 1 output chunk,none⟩ rfl advanced
          apply eventually_trans outputMachine _ _ _ reached
          rintro ⟨⟨next,pc⟩,nextWorld⟩ ⟨position,facts,sameWorld⟩
          change pc=base+43 at position
          subst pc
          change nextWorld=⟨emit 1 output chunk,none⟩ at sameWorld
          subst nextWorld
          change next.dmem=after.dmem ∧ next.zmms=after.zmms ∧ next.regs=
            {after.regs with
              rax := after.regs.rdi
              rsi := after.regs.rsi+after.regs.rax
              rdx := after.regs.rdx-after.regs.rax} at facts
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
          have nextNumber : next.regs.rax=1 := by rw [nextRegisters]; exact afterDescriptor
          have nextDescriptor : next.regs.rdi=1 := by rw [nextRegisters]; exact afterDescriptor
          have progress := flush_remaining_progress after.regs.rdx after.regs.rax nativePositive (by
            rw [amount,afterCount]
            exact fitsCount)
          have nextCount : next.regs.rdx.toNat=remaining-chunk.size := by
            rw [nextRegisters,progress.1,afterCount,amount]
          have oldPointer : after.regs.rsi=UInt64.ofBitVec
              ((base+2121920).toBitVec+BitVec.ofNat 64 done) := loop.pointer
          have nextPointer : next.regs.rsi=UInt64.ofBitVec
              ((base+2121920).toBitVec+BitVec.ofNat 64 (done+chunk.size)) := by
            rw [nextRegisters,oldPointer]
            simpa only [amount] using flush_pointer_advance (UInt64.ofBitVec (base+2121920).toBitVec) after.regs.rax done
          apply induction (remaining-chunk.size) (by omega) (done+chunk.size)
            ⟨⟨next,base+43⟩,⟨emit 1 output chunk,none⟩⟩ (by omega)
          refine ⟨rfl,nextFrame,nextNumber,nextDescriptor,nextCount,nextPointer,?_,rfl,stdout,stderr⟩
          have total := loop.total
          omega

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The whole compiled flush either returns after the exact buffered output or exits
with status three after an exact output prefix. Every write response is quantified. -/
theorem flush_complete_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64)
    (resources : FlushResources owned caller base stop payload) :
    Eventually outputMachine (FlushResult owned caller base stop initial payload)
      ⟨⟨caller,base⟩,⟨initial,none⟩⟩ := by
  by_cases empty : payload.size=0
  · have count : Mem.loadInt caller.dmem (base+2121888).toBitVec 8=some 0 := by
      simpa only [empty,show ((0 : Nat) : Int)=0 by rfl] using resources.countWord
    have reached := flush_empty_world owned caller base stop ⟨initial,none⟩ rfl
      resources.code resources.codeOwned resources.stackOwned resources.disjoint
      (fun offset member => resources.outside offset (by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega)) count resources.returnWord
    apply eventually_weaken outputMachine _ _ _ ?_ reached
    rintro final ⟨position,returned,sameWorld⟩
    have frame : WordFrame caller caller := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have result := flush_return_frame owned caller caller base caller.regs.rax final.cpu
      frame returned resources.disjoint
    apply Or.inl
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
    apply flush_loop_world owned caller initial payload base stop resources payload.size 0
      ⟨⟨current,base+43⟩,⟨initial,none⟩⟩ positive
    refine ⟨rfl,?_,?_,?_,?_,?_,by omega,rfl,?_,rfl⟩
    · exact ⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
        by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
    · rw [registers]
    · rw [registers]
    · simpa only [registers] using lengthNat
    · simp only [registers,BitVec.add_zero]
    · simp only [List.take_zero,List.append_nil]

/-- The terminating world contract has an actual reachable final state. -/
theorem flush_complete_witness (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64)
    (resources : FlushResources owned caller base stop payload) :
    ∃ final, FlushResult owned caller base stop initial payload final := by
  exact output_eventually_witness _ _ (flush_complete_world owned caller initial payload base stop resources)

/-- Every finite CPU/kernel prefix is admitted until the proved flush result. -/
theorem flush_complete_safe (owned : BitVec 64 → Prop) (caller : MachineData)
    (initial : OutputWorld) (payload : ByteArray) (base stop : Int64)
    (resources : FlushResources owned caller base stop payload) :
    ∀ count, safePrefix outputMachine (FlushResult owned caller base stop initial payload)
      count ⟨⟨caller,base⟩,⟨initial,none⟩⟩ := by
  exact eventually_safe_prefixes (flush_complete_world owned caller initial payload base stop resources)

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

/-- Equal observed byte lists realize the unchanged Lean output action. -/
theorem flush_put_spec (initial payload output : ByteArray)
    (trace : output.toList=initial.toList ++ payload.toList) :
    (Mochi.Disk.R2.Read.put payload).run initial=(Except.ok (),output) := by
  have equality : output=initial ++ payload := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa only [Mochi.Impl.BA.toList_data,ByteArray.toList_data_append] using trace
  change (Except.ok (),initial ++ payload)=(Except.ok (),output)
  rw [equality]

/-- Any live normal result equals the original Lean put and retains its exact caller frame. -/
theorem flush_result_refines (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (initial : OutputWorld) (payload : ByteArray)
    (final : WorldState ProcessWorld)
    (result : FlushResult owned caller base stop initial payload final)
    (live : final.world.status=none) :
    final.cpu.pc=stop ∧
      (Mochi.Disk.R2.Read.put payload).run initial.stdout=(Except.ok (),final.world.output.stdout) ∧
      final.world.output.stderr=initial.stderr ∧
      (∃ value : UInt8, ByteReturn owned caller value final.cpu) ∧
      final.cpu.data.zmms=caller.zmms ∧
      Mem.loadInt final.cpu.data.dmem (base+2121888).toBitVec 8=some 0 := by
  rcases result with ⟨pc,alive,trace,stderr,frame,vectors,count⟩ | ⟨halted,rest⟩
  · exact ⟨pc,flush_put_spec initial.stdout payload final.world.output.stdout trace,stderr,frame,vectors,count⟩
  · rw [live] at halted
    cases halted

end Mochi.Machine.Mread.Syscall
