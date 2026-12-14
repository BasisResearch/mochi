import MochiMread.ErrorByteInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The real byte CALL pushes its return word and performs both exact native buffer stores. -/
theorem die3_byte_call_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (payload : ByteArray) (world : ProcessWorld)
    (live : world.status=none) (inputs : ErrorByteInputs owned data base payload) :
    Eventually errorMachine (ErrorByteResult owned data base payload world)
      ⟨⟨data,base+59⟩,world⟩ := by
  obtain ⟨old,slot⟩ := inputs.slot
  have different : base+59≠base+Int64.ofInt (-128) := by
    intro same
    have bits := congrArg Int64.toBitVec same
    simp only [Int64.toBitVec_add] at bits
    have impossible := (BitVec.add_right_inj base.toBitVec).mp bits
    exact (by decide : (59 : Int64).toBitVec≠(Int64.ofInt (-128)).toBitVec) impossible
  have entered : runsWith (optionalCpuEngine errorCpu) (base+Int64.ofInt (-128))
      (fun state => state.data=nearCallData data (base+64)) 1 ⟨data,base+59⟩ := by
    apply die3_call_59_exec _ error_scalar_executor data base (base+Int64.ofInt (-128))
      old 0 _ inputs.code different slot
    simp only [runsWith,↓reduceIte]
  have reached := error_cpu_block_world _ _ 1 _ world live entered
  apply eventually_trans errorMachine _ _ _ reached
  rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,sameData,sameWorld⟩
  change pc=base+Int64.ofInt (-128) at position
  subst pc
  change current=nearCallData data (base+64) at sameData
  subst current
  change currentWorld=world at sameWorld
  subst currentWorld
  let caller := nearCallData data (base+64)
  let helperBase := base+Int64.ofInt (-128)
  let length := payload.size.toUInt64
  have lengthNat : length.toNat=payload.size := by
    apply UInt64.toNat_ofNat_of_lt'
    have bound := inputs.short
    change payload.size<2^64
    omega
  have lengthBits : length.toBitVec=BitVec.ofNat 64 payload.size := by
    rfl
  have countAddress : (helperBase+2121184).toBitVec=(base+2121056).toBitVec := by
    simp only [helperBase,Int64.add_assoc]
    rfl
  have bufferAddress : (helperBase+2121216).toBitVec=(base+2121088).toBitVec := by
    simp only [helperBase,Int64.add_assoc]
    rfl
  have memory := nearCallData_memory owned data (base+64) inputs.callSeparate
  have bufferMemory : ∀ p, (∃ i : Nat, i<65536 ∧ p=(base+2121088).toBitVec+BitVec.ofNat 64 i) →
      caller.dmem.get? p=data.dmem.get? p := by
    apply nearCallData_memory
    rintro p ⟨i,iBound,rfl⟩ j jBound
    exact Ne.symm (inputs.bufferStackDisjoint j jBound i iBound)
  have byteDisjoint : ∀ p, ErrorFlushOwned owned data p → p≠(helperBase+2121216).toBitVec+length.toBitVec := by
    intro p member
    rw [bufferAddress,lengthBits]
    rcases member with kept | ⟨i,bounded,rfl⟩
    · exact inputs.byteDisjoint p kept
    · exact inputs.bufferStackDisjoint i bounded payload.size inputs.short
  have countDisjoint : ∀ p, ErrorFlushOwned owned data p → ∀ i, i<8 →
      p≠(helperBase+2121184).toBitVec+BitVec.ofNat 64 i := by
    intro p member i bounded
    rw [countAddress]
    rcases member with kept | ⟨j,jBound,rfl⟩
    · exact inputs.countDisjoint p kept i bounded
    · exact inputs.countStackDisjoint j jBound i bounded
  have payloadRead : BytesAt caller.dmem (helperBase+2121216).toBitVec payload.toList := by
    rw [bufferAddress]
    apply bytesAt_frame bufferMemory _ inputs.payloadRead
    intro i bounded
    refine ⟨i,?_,rfl⟩
    rw [Mochi.Impl.BA.length_toList] at bounded
    have short := inputs.short
    omega
  obtain ⟨oldByte,byteSlot⟩ := inputs.byteSlot
  have byteAfter : Mem.loadInt caller.dmem ((helperBase+2121216).toBitVec+length.toBitVec) 1=some oldByte := by
    rw [bufferAddress,lengthBits]
    have same : Mem.loadInt caller.dmem ((base+2121088).toBitVec+BitVec.ofNat 64 payload.size) 1=
        Mem.loadInt data.dmem ((base+2121088).toBitVec+BitVec.ofNat 64 payload.size) 1 := by
      apply Mem.loadInt_congr
      intro i bounded
      have zero : i=0 := by omega
      subst i
      simpa only [BitVec.add_zero] using bufferMemory _ ⟨payload.size,inputs.short,rfl⟩
    rw [same]
    exact byteSlot
  have countAfter : Mem.loadInt caller.dmem (helperBase+2121184).toBitVec 8=some (length.toNat : Int) := by
    rw [countAddress,lengthNat]
    rw [error_stack_load_frame data (base+64) (base+2121056).toBitVec (by
      intro i iBound j jBound
      exact Ne.symm (inputs.countStackDisjoint j jBound i iBound))]
    exact inputs.countWord
  have completed := put_char_short_world (ErrorFlushOwned owned data) caller helperBase (base+64)
    length oldByte payload world live (bytesAt_frame memory inputs.helperOwned inputs.helper)
    (fun i bounded => Or.inl (inputs.helperOwned i bounded))
    (by
      intro i bounded
      right
      refine ⟨i,bounded,?_⟩
      simp only [caller,nearCallData,eqCallData,UInt64.toBitVec_sub,show (8 : UInt64).toBitVec=8#64 by rfl])
    byteDisjoint countDisjoint inputs.outside (by rw [lengthNat]; exact inputs.short) lengthNat.symm
    payloadRead byteAfter countAfter (error_call_return_word data (base+64) inputs.returnNonnegative)
  have lifted := error_output_eventually _ _ completed
  apply eventually_weaken errorMachine _ _ _ ?_ lifted
  rintro final ⟨position,sameWorld,returned,vectors,count,bytes,spec⟩
  refine ⟨position,sameWorld,returned,vectors,?_,?_⟩
  · simpa only [countAddress] using count
  · simpa only [bufferAddress,caller,nearCallData,eqCallData] using bytes

end Mochi.Machine.Mread
