import MochiMread.TextLatinOutputState

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def TextLatinFullByteResult (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (pending : ByteArray) (byte : UInt8) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=base+
      (if caller.regs.r9.toBitVec-(caller.regs.r8+1).toBitVec==0#64 then 267 else 216) ∧
    final.world.status=none ∧ final.world.output.stderr=initial.stderr ∧
    ∃ nextPending : ByteArray, TextLatinOutputState owned caller final.cpu.data base nextPending ∧
      final.world.output.stdout.toList ++ nextPending.toList=
        initial.stdout.toList ++ (textLatinStep pending byte).toList) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=initial.stderr ∧
    ∃ sent, sent≤pending.size ∧
      final.world.output.stdout.toList=initial.stdout.toList ++ pending.toList.take sent)

theorem text_latin_full_byte_world (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (initial : OutputWorld) (pending : ByteArray) (byte : UInt8)
    (resources : TextLatinFlushResources caller base pending)
    (descriptor : caller.regs.rdi=1)
    (codeOwned : ∀ index, index<readerPutTextBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : owned caller.regs.r8.toBitVec)
    (bufferSeparate : ∀ address, owned address → ∀ index, index<65536 →
      address≠(base+2118240).toBitVec+BitVec.ofNat 64 index)
    (countSeparate : ∀ address, owned address → ∀ index, index<8 →
      address≠(base+2118208).toBitVec+BitVec.ofNat 64 index)
    (bufferRegister : caller.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec)
    (readable : Mem.loadInt caller.dmem caller.regs.r8.toBitVec 1=some (byte.toNat : Int))
    (slots : TextLatinSlots caller.dmem base)
    (countWord : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (pending.size : Int)) :
    Eventually textMachine (TextLatinFullByteResult owned caller base initial pending byte)
      ⟨⟨caller,base+216⟩,⟨initial,none⟩⟩ := by
  let length := UInt64.ofNat pending.size
  have lengthNat : length.toNat=pending.size := (text_latin_pending_word pending resources.bound).1
  have nativeCount : Mem.loadInt caller.dmem (base+2118208).toBitVec 8=some (length.toNat : Int) := by
    rw [lengthNat]
    exact countWord
  by_cases room : pending.size≤65534
  · have nativeRoom : length.toNat≤65534 := by rw [lengthNat]; exact room
    obtain ⟨first,second,firstSlot,secondSlot⟩ := text_latin_current_slots caller.dmem base length slots nativeRoom
    have firstSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+length.toBitVec := by
      intro address member
      exact bufferSeparate address member pending.size (by omega)
    have secondBits : (length+1).toBitVec=BitVec.ofNat 64 (pending.size+1) := by
      change BitVec.ofNat 64 pending.size+1#64=BitVec.ofNat 64 (pending.size+1)
      rw [BitVec.ofNat_add]
    have secondSeparate : ∀ address, owned address → address≠(base+2118240).toBitVec+(length+1).toBitVec := by
      intro address member
      rw [secondBits]
      exact bufferSeparate address member (pending.size+1) (by omega)
    have completed := text_latin_iteration_world owned caller base length pending byte initial first second
      resources.code codeOwned sourceOwned firstSeparate secondSeparate countSeparate nativeRoom bufferRegister
      readable firstSlot secondSlot nativeCount lengthNat.symm resources.payloadRead
    apply eventually_weaken textMachine _ _ _ ?_ completed
    rintro final ⟨position,world,result⟩
    have state : TextLatinOutputState owned caller final.cpu.data base (textLatinStep pending byte) := by
      rw [text_latin_output_state_eq_byte_state]
      exact result.byteState slots room
    apply Or.inl
    refine ⟨position,?_,?_,⟨textLatinStep pending byte,state,?_⟩⟩
    · rw [world]
    · rw [world]
    · rw [world]
  · have noRoom : ¬length.toNat≤65534 := by rw [lengthNat]; exact room
    have prepared := text_latin_capacity_world caller base length ⟨initial,none⟩ rfl resources.code nativeCount
      (by rw [lengthNat]; exact resources.bound)
    simp only [noRoom,ite_false] at prepared
    apply eventually_trans textMachine _ _ _ prepared
    rintro ⟨⟨current,pc⟩,world⟩ ⟨position,⟨memory,vectors,registers⟩,sameWorld⟩
    change pc=base+320 at position
    subst pc
    change world=⟨initial,none⟩ at sameWorld
    subst world
    change current.dmem=caller.dmem at memory
    change current.zmms=caller.zmms at vectors
    change current.regs={caller.regs with rdx := length,rax := length+2,rcx := length+1} at registers
    have currentCode : BytesAt current.dmem base.toBitVec readerPutTextBytes := by
      rw [memory]
      exact resources.code
    have currentPayload : BytesAt current.dmem (base+2118240).toBitVec pending.toList := by
      rw [memory]
      exact resources.payloadRead
    have currentResources : TextLatinFlushResources current base pending :=
      ⟨currentCode,currentPayload,resources.bound,resources.admission⟩
    have completed := text_latin_flush_byte_world owned current base initial pending byte currentResources
      (by omega) (by rw [registers]; exact lengthNat) (by simpa only [registers] using descriptor)
      codeOwned (by rw [registers]; exact sourceOwned)
      (by intro address member; simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using
        bufferSeparate address member 0 (by decide))
      (by intro address member; exact bufferSeparate address member 1 (by decide))
      countSeparate (by rw [registers]; exact bufferRegister)
      (by rw [memory,registers]; exact readable) (by rw [memory]; exact slots)
      (by rw [memory]; exact countWord)
    apply eventually_weaken textMachine _ _ _ ?_ completed
    intro final outcome
    rcases outcome with success | failed
    · obtain ⟨position,live,state,stdout,stderr⟩ := success
      have frame : WordFrame caller current :=
        ⟨memory,vectors,by rw [registers],by rw [registers],by rw [registers],
          by rw [registers],by rw [registers],by rw [registers],by rw [registers]⟩
      have callerFrame := (StringFrame.refl owned caller).readOnly frame
      have rebased : TextLatinByteState owned caller final.cpu.data base ByteArray.empty byte :=
        ⟨callerFrame.trans state.frame,by simpa only [registers] using state.source,
          by simpa only [registers] using state.ending,by simpa only [registers] using state.buffer,
          by simpa only [registers] using state.descriptor,state.pendingAt,state.countWord,state.slots,state.bound⟩
      have represented : TextLatinOutputState owned caller final.cpu.data base (textLatinStep ByteArray.empty byte) := by
        rw [text_latin_output_state_eq_byte_state]
        exact rebased
      apply Or.inl
      refine ⟨?_,live,stderr,⟨textLatinStep ByteArray.empty byte,represented,?_⟩⟩
      · simpa only [registers] using position
      · exact text_latin_flush_step_trace initial final.world.output pending byte stdout
    · exact Or.inr failed

end Mochi.Machine.Mread
