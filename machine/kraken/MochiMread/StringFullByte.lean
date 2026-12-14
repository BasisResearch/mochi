import MochiMread.StringShortByte
import MochiMread.StringFullBufferReady

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- A full buffer is written completely before the next source byte is inserted into slot zero. -/
theorem put_string_full_byte_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (byte : UInt8) (rest expected : List UInt8) (payload stderr : ByteArray) (output : OutputWorld)
    (input : StringLoopInput owned caller base (byte::rest) payload data)
    (fullBuffer : payload.size=65536) (errorStream : output.stderr=stderr)
    (represented : output.stdout.toList++payload.toList++(byte::rest)=expected) :
    Eventually stringMachine (StringByteResult owned caller base stderr expected rest)
      ⟨⟨data,base+88⟩,⟨output,none⟩⟩ := by
  have flushResources : StringFlushResources data base payload :=
    ⟨resources.currentCode input.pending.frame,input.pending.readable,fullBuffer,resources.admission⟩
  have nativeFull : data.regs.rdx=65536 := by
    apply UInt64.toNat_inj.mp
    simpa only [show (65536 : UInt64).toNat=65536 by decide,fullBuffer] using input.count
  have reached := put_string_full_buffer_ready_world data base output payload byte flushResources
    input.descriptor nativeFull input.buffer (by simpa only [List.headD_cons] using input.character)
  apply eventually_trans stringMachine _ _ _ reached
  rintro ⟨⟨after,pc⟩,⟨afterOutput,status⟩⟩ result
  rcases result with normal | failed
  · obtain ⟨position,live,frame,index,count,buffer,sourceReg,character,descriptor,stdout,stderrEq⟩ := normal
    dsimp only at position live frame index count buffer sourceReg character descriptor stdout stderrEq
    subst pc
    subst status
    have pending := input.pending.readOnly frame
    have source : BytesAt after.dmem after.regs.r8.toBitVec (byte::(rest++[0])) := by
      simpa only [frame.memory,sourceReg,List.cons_append] using input.source
    have sourceOwned : ∀ index, index < (byte::(rest++[0])).length →
        owned (after.regs.r8.toBitVec+BitVec.ofNat 64 index) := by
      simpa only [sourceReg,List.cons_append] using input.sourceOwned
    have nextOwned : owned (after.regs.r8+1).toBitVec := sourceOwned 1 (by simp)
    obtain ⟨oldByte,byteSlot⟩ := put_string_mapped_slot after.dmem base 0 (by decide) pending.mapped
    have byteSlotEq : Mem.loadInt after.dmem ((base+2121648).toBitVec+0#64) 1=some oldByte := by
      simpa only [show (0 : UInt64).toBitVec=0#64 by rfl] using byteSlot
    have inserted := put_string_flushed_insert_world owned after base byte (rest.headD 0)
      oldByte (payload.size : Int) ⟨afterOutput,none⟩ rfl (resources.currentCode pending.frame)
      resources.codeOwned nextOwned (by
        intro address member
        simpa only [show BitVec.ofNat 64 0=0#64 by rfl] using
          resources.bufferDisjoint address member 0 (by decide)) resources.countDisjoint
      index count buffer character byteSlotEq pending.count
      (put_string_source_next after.dmem after.regs.r8 byte rest source)
    apply eventually_weaken stringMachine _ _ _ ?_ inserted
    rintro final ⟨position,stored,sameWorld⟩
    have emptyRead : BytesAt after.dmem (base+2121648).toBitVec ByteArray.empty.toList := by
      intro index bounded
      simp only [ByteArray.toList_empty,List.length_nil] at bounded
      omega
    have nextInput := put_string_inserted_input owned caller after base payload ByteArray.empty 0 byte rest
      final.cpu pending (by decide) rfl emptyRead source sourceOwned descriptor buffer stored
    apply Or.inl
    refine ⟨position,?_,?_,ByteArray.empty.push byte,nextInput,?_⟩
    · rw [sameWorld]
    · rw [sameWorld]
      exact stderrEq.trans errorStream
    · rw [sameWorld]
      apply put_string_push_equation
      simp only [ByteArray.toList_empty,List.append_nil]
      rw [stdout]
      exact represented
  · apply Eventually.done
    apply Or.inr
    obtain ⟨terminal,sameError,sent,bounded,trace⟩ := failed
    refine ⟨terminal,sameError.trans errorStream,?_⟩
    exact put_string_failure_prefix output.stdout afterOutput.stdout payload (byte::rest) expected sent trace represented

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_full_byte_world
