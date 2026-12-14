import MochiMread.NumberShortByte
import MochiMread.NumberFullBuffer

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- A full buffer executes every real partial-write retry before consuming the retained source byte. -/
theorem put_number_full_byte_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base : Int64) (resources : NumberOutputResources owned caller base) (byte : UInt8)
    (rest expected : List UInt8) (payload stderr : ByteArray) (output : OutputWorld)
    (input : NumberBufferInput owned caller base (byte::rest) payload data)
    (full : payload.size=65536) (character : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (errorStream : output.stderr=stderr)
    (represented : output.stdout.toList++payload.toList++(byte::rest)=expected) :
    Eventually numberMachine (NumberByteResult owned caller base stderr expected rest)
      ⟨⟨data,base+200⟩,⟨output,none⟩⟩ := by
  have flushResources : NumberFlushResources data base payload :=
    ⟨resources.currentCode input.toNumberBufferCore,input.bufferBytes,full,resources.admission⟩
  have count : data.regs.rdx=65536 := by
    apply UInt64.toNat_inj.mp
    simpa only [full,show (65536 : UInt64).toNat=65536 by decide] using input.countRegister
  have flushed := put_number_full_buffer_world data base output payload byte flushResources count
    input.bufferRegister character
  apply eventually_trans numberMachine _ _ _ flushed
  rintro ⟨⟨current,pc⟩,⟨currentOutput,status⟩⟩ result
  rcases result with normal | failed
  · obtain ⟨position,live,frame,index,count,buffer,source,currentCharacter,stdout,stderr⟩ := normal
    dsimp only at position live frame index count buffer source currentCharacter stdout stderr
    subst pc
    subst status
    have core := input.toNumberBufferCore.readOnly frame.toWordFrame source frame.sentinel
    obtain ⟨oldByte,byteSlot⟩ := put_number_mapped_slot current.dmem base 0 (by decide) core.mapped
    have countSlot : Mem.loadInt current.dmem (base+2121456).toBitVec 8=some (payload.size : Int) := by
      simpa only [frame.memory] using input.countWord
    have inserted := put_number_flushed_insert_world owned current base byte oldByte (payload.size : Int)
      ⟨currentOutput,none⟩ rfl (resources.currentCode core) resources.codeOwned
      (by
        intro address member
        simpa only [show BitVec.ofNat 64 0=0#64 by rfl] using resources.byteDisjoint address member 0 (by decide))
      resources.countDisjoint index count buffer currentCharacter byteSlot countSlot
    apply eventually_weaken numberMachine _ _ _ ?_ inserted
    rintro final ⟨position,inserted,sameWorld⟩
    have emptyBytes : BytesAt current.dmem (base+2121488).toBitVec ByteArray.empty.toList := by
      simp only [ByteArray.toList_empty]
      intro index impossible
      simp at impossible
    have nextInput := core.inserted 0 ByteArray.empty inserted (by decide) rfl emptyBytes
    apply Or.inl
    refine ⟨position,?_,?_,ByteArray.empty.push byte,nextInput,?_⟩
    · rw [sameWorld]
    · rw [sameWorld,stderr]
      exact errorStream
    · rw [sameWorld]
      change currentOutput.stdout.toList++(ByteArray.empty.push byte).toList++rest=expected
      rw [stdout]
      simpa only [Mochi.Impl.BA.toList_push,ByteArray.toList_empty,List.nil_append,
        List.append_assoc,List.singleton_append] using represented
  · obtain ⟨status,sameError,sent,fits,trace⟩ := failed
    apply Eventually.done
    apply Or.inr
    refine ⟨status,sameError.trans errorStream,?_⟩
    exact put_string_failure_prefix output.stdout currentOutput.stdout payload (byte::rest) expected sent
      trace represented

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_full_byte_world
