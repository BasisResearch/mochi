import MochiMread.ChunksContract

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Every actual outer iteration decreases the remaining source length, including all partial writes and optional advice loops. -/
theorem put_slice_chunks_loop_world (caller : MachineData) (base : Int64) (initial : OutputWorld)
    (payload : ByteArray) (count : Nat) (resources : PutSliceChunksResources caller base payload count) :
    ∀ remaining done counter (state : WorldState ProcessWorld), 0<remaining →
      PutSliceChunksLoop caller base initial payload done remaining counter state →
      Eventually adviceMachine (PutSliceChunksResult caller base initial payload) state := by
  intro remaining
  induction remaining using Nat.strongRecOn with
  | ind remaining induction =>
    rintro done counter ⟨⟨current,pc⟩,world⟩ positive loop
    have position := loop.atHead
    change pc=base+475 at position
    subst pc
    have currentPositive : 0<current.regs.r9.toNat := by rw [loop.remainingCount]; exact positive
    let take := (putSliceChunkWord current.regs.r9).toNat
    have progress := put_slice_chunk_progress current.regs.r9 currentPositive
    have takePositive : 0<take := progress.1
    have takeBound : take≤remaining := by simpa only [loop.remainingCount] using progress.2.1
    have doneBound : done+take≤payload.size := by have total := loop.total; omega
    let fragment := payload.extract done (done+take)
    have fragmentSize : fragment.size=take := put_slice_extract_size payload done take (by omega) (by omega)
    have piece : fragment.toList=(payload.toList.drop done).take fragment.size := by
      rw [fragmentSize]
      exact put_slice_extract_list payload done take
    have allRead : BytesAt current.dmem caller.regs.r8.toBitVec payload.toList := by
      apply loop.memory.bytes _ _ resources.payloadRead
      intro index bounded
      apply resources.sourceSeparate index
      simpa only [Mochi.Impl.BA.length_toList] using bounded
    have selectedRead : BytesAt current.dmem current.regs.r8.toBitVec fragment.toList := by
      have selected := put_slice_source_bytes current.dmem caller.regs.r8.toBitVec payload done take allRead
        (by omega) (by omega)
      rw [loop.pointer]
      exact selected
    have step := put_slice_chunk_step_world current base counter world.output fragment count
      (loop.memory.code resources.code) selectedRead currentPositive fragmentSize loop.counterWord
      (loop.memory.maps resources.maps _) resources.admission
    have alive := loop.live
    change world.status=none at alive
    have sameWorld : world=⟨world.output,none⟩ := by
      cases world with
      | mk output status =>
        change status=none at alive
        subst status
        rfl
    rw [←sameWorld] at step
    apply eventually_trans adviceMachine _ _ _ step
    rintro ⟨⟨next,pc⟩,nextWorld⟩ result
    rcases result with complete | failed
    · let nextCounter : UInt64 := if (putSliceChunkWord current.regs.r9+counter).toNat≤262143
        then putSliceChunkWord current.regs.r9+counter else 0
      have nextBound : nextCounter.toNat≤262143 := by
        dsimp [nextCounter]
        split
        · assumption
        · decide
      have nextWord : Mem.loadInt next.dmem (base+2119552).toBitVec 8=some (nextCounter.toNat : Int) :=
        complete.counter.trans (by dsimp [nextCounter]; split <;> rfl)
      have memoryWord := complete.frame.memory
      change next.dmem=Mem.storeInt current.dmem (base+2119552).toBitVec 8
        (if (putSliceChunkWord current.regs.r9+counter).toNat≤262143
          then (putSliceChunkWord current.regs.r9+counter).toBitVec.toInt else 0) at memoryWord
      have nextMemory : PutSliceChunkMemory caller.dmem next.dmem base := by
        rw [memoryWord]
        exact loop.memory.store _
      have nextVectors : next.zmms=caller.zmms := complete.frame.vectors.trans loop.vectors
      have nextStack : next.regs.rsp=caller.regs.rsp := complete.frame.stack.trans loop.stack
      have nextR14 : next.regs.r14=caller.regs.r14 := complete.frame.r14.trans loop.r14
      have nextR15 : next.regs.r15=caller.regs.r15 := complete.frame.r15.trans loop.r15
      have nextCount : next.regs.r9.toNat=remaining-take := by
        have length := complete.frame.r9
        change next.regs.r9=current.regs.r9-putSliceChunkWord current.regs.r9 at length
        rw [length,progress.2.2.1,loop.remainingCount]
      have nextPointer : next.regs.r8=UInt64.ofBitVec
          (caller.regs.r8.toBitVec+BitVec.ofNat 64 (done+take)) := by
        have pointer := complete.frame.r8
        change next.regs.r8=current.regs.r8+putSliceChunkWord current.regs.r9 at pointer
        rw [pointer,loop.pointer]
        exact flush_pointer_advance caller.regs.r8 (putSliceChunkWord current.regs.r9) done
      have nextStdout : nextWorld.output.stdout.toList=initial.stdout.toList++payload.toList.take (done+take) := by
        calc
          nextWorld.output.stdout.toList=(world.output.stdout++fragment).toList := by
            simpa only [Mochi.Impl.BA.toList_append] using complete.stdout
          _=initial.stdout.toList++payload.toList.take (done+take) := by
            simpa only [fragmentSize] using flush_trace_append initial.stdout payload world.output.stdout
              fragment done loop.stdout piece
      have nextStderr : nextWorld.output.stderr=initial.stderr := complete.stderr.trans loop.stderr
      have lastIff : (current.regs.r9.toBitVec-(putSliceChunkWord current.regs.r9).toBitVec=0#64) ↔ remaining=take := by
        rw [bv_sub_zero_nat]
        change current.regs.r9.toNat=(putSliceChunkWord current.regs.r9).toNat ↔ remaining=take
        rw [loop.remainingCount]
      by_cases last : remaining=take
      · have position : pc=base+631 := by
          simpa only [lastIff.mpr last,↓reduceIte] using complete.continuation
        subst pc
        have doneAll : done+take=payload.size := by have total := loop.total; omega
        have exhausted : next.regs.r9=0 := by
          apply UInt64.toNat_inj.mp
          change next.regs.r9.toNat=0
          rw [nextCount,last,Nat.sub_self]
        rw [doneAll] at nextPointer nextStdout
        have taken : payload.toList.take payload.size=payload.toList := by
          rw [←Mochi.Impl.BA.length_toList payload,List.take_length]
        rw [taken] at nextStdout
        exact Eventually.done _ (Or.inl ⟨rfl,nextMemory,nextVectors,nextStack,nextR14,nextR15,
          exhausted,nextPointer,⟨nextCounter,nextBound,nextWord⟩,complete.live,nextStdout,nextStderr⟩)
      · have nonzero : ¬(current.regs.r9.toBitVec-(putSliceChunkWord current.regs.r9).toBitVec=0#64) :=
          fun zero => last (lastIff.mp zero)
        have position : pc=base+475 := by simpa only [nonzero,↓reduceIte] using complete.continuation
        subst pc
        apply induction (remaining-take) (by omega) (done+take) nextCounter
          ⟨⟨next,base+475⟩,nextWorld⟩ (by omega)
        refine ⟨rfl,nextMemory,nextVectors,nextStack,nextR14,nextR15,nextCount,nextPointer,?_,nextBound,
          nextWord,complete.live,nextStdout,nextStderr⟩
        have total := loop.total
        omega
    · obtain ⟨status,stderr,sent,sentBound,stdout⟩ := failed
      have wholeBound : done+sent≤payload.size := by rw [fragmentSize] at sentBound; omega
      apply Eventually.done
      refine Or.inr ⟨status,stderr.trans loop.stderr,done+sent,wholeBound,?_⟩
      rw [stdout,loop.stdout,piece,List.take_take,Nat.min_eq_left sentBound,List.take_add,List.append_assoc]

end Mochi.Machine.Mread
