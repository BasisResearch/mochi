import MochiMread.TextLatinStreamContract

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Every remaining source byte terminates through the real capacity, flush, encoding and pointer-test instructions. -/
theorem text_latin_stream_loop_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (base : Int64) (origin : UInt64) (bytes : ByteArray)
    (resources : TextLatinStreamResources owned caller base origin bytes) :
    ∀ remaining index pending (state : WorldState ProcessWorld),
      0<remaining → index+remaining=bytes.size → state.cpu.pc=base+216 →
      TextLatinCursor owned caller base origin bytes index pending state →
      Eventually textMachine
        (TextLatinStreamResult owned caller base origin bytes state.world.output index pending) state := by
  intro remaining
  induction remaining using Nat.strongRecOn with
  | ind remaining induction =>
    rintro index pending ⟨⟨current,pc⟩,⟨output,status⟩⟩ positive total position cursor
    change pc=base+216 at position
    subst pc
    have live := cursor.live
    change status=none at live
    subst status
    have inside : index<bytes.size := by omega
    have currentSource : current.regs.r8=origin+UInt64.ofNat index := cursor.source
    have currentEnding : current.regs.r9=origin+UInt64.ofNat bytes.size := cursor.ending
    have currentCode := cursor.currentCode resources
    have currentResources : TextLatinFlushResources current base pending :=
      ⟨currentCode,cursor.pendingAt,cursor.bound,resources.admission⟩
    have ownedSource : owned current.regs.r8.toBitVec := by
      rw [currentSource]
      exact resources.sourceOwned index inside
    have advanced := text_latin_full_byte_world owned current base output pending bytes[index]
      currentResources cursor.descriptor resources.codeOwned ownedSource resources.bufferSeparate
      resources.countSeparate cursor.buffer (cursor.currentByte resources inside) cursor.slots cursor.countWord
    apply eventually_trans textMachine _ _ _ advanced
    intro next outcome
    rcases outcome with success | failed
    · obtain ⟨position,live,byteStderr,⟨nextPending,result,step⟩⟩ := success
      change next.cpu.pc=base+
        (if current.regs.r9.toBitVec-(current.regs.r8+1).toBitVec==0#64 then 267 else 216) at position
      have guard := text_latin_pointer_finished origin index bytes.size resources.sourceBound inside
      have atNext : next.cpu.pc=base+(if index+1=bytes.size then 267 else 216) := by
        simpa only [currentEnding,currentSource,guard,decide_eq_true_eq] using position
      have nextCursor := cursor.next result live
      have trace := text_latin_stream_next output next.world.output bytes pending nextPending index inside step
      by_cases finished : index+1=bytes.size
      · apply Eventually.done next
        apply Or.inl
        refine ⟨?_,byteStderr,⟨nextPending,?_,?_⟩⟩
        · simpa only [finished,ite_true] using atNext
        · simpa only [finished] using nextCursor
        · simpa only [finished,text_latin_fold_finish] using trace
      · have atLoop : next.cpu.pc=base+216 := by simpa only [finished,ite_false] using atNext
        have rest := induction (remaining-1) (by omega) (index+1) nextPending next
          (by omega) (by omega) atLoop nextCursor
        apply eventually_weaken textMachine _ _ _ ?_ rest
        intro final result
        rcases result with returned | rejected
        · obtain ⟨position,stderr,⟨lastPending,lastCursor,stdout⟩⟩ := returned
          exact Or.inl ⟨position,stderr.trans byteStderr,⟨lastPending,lastCursor,stdout.trans trace⟩⟩
        · obtain ⟨status,stderr,⟨suffix,stdout⟩⟩ := rejected
          exact Or.inr ⟨status,stderr.trans byteStderr,⟨suffix,stdout.trans trace⟩⟩
    · obtain ⟨status,stderr,⟨sent,fits,stdout⟩⟩ := failed
      obtain ⟨suffix,trace⟩ := text_latin_stream_failure output next.world.output bytes pending index sent (by omega) stdout
      exact Eventually.done next (Or.inr ⟨status,stderr,⟨suffix,trace⟩⟩)

end Mochi.Machine.Mread
