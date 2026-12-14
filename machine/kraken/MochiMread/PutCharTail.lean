import MochiMread.PutCharPrepare

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
attribute [local irreducible] runsWith

/-- The complete short-buffer tail writes the character, updates the count and returns
through five actual instructions while retaining every protected byte. -/
theorem put_char_short_tail_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (length : UInt64) (byte : UInt8)
    (oldByte oldCount : Int)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (codeOwned : ∀ index, index < putCharBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (stackOwned : ∀ index, index < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 index))
    (byteDisjoint : ∀ address, owned address → address ≠ (base+2121216).toBitVec+length.toBitVec)
    (countDisjoint : ∀ address, owned address → ∀ index, index < 8 →
      address ≠ (base+2121184).toBitVec+BitVec.ofNat 64 index)
    (slotsDisjoint : ∀ index, index < 8 →
      (base+2121184).toBitVec+BitVec.ofNat 64 index ≠ (base+2121216).toBitVec+length.toBitVec)
    (outside : ∀ offset : Nat, offset ∈ [19,23,30,34,41] → base+.ofNat offset ≠ stop)
    (countRegister : data.regs.rdx=length)
    (byteRegister : data.regs.r9.toBitVec.take 8=byte.toBitVec)
    (byteSlot : Mem.loadInt data.dmem ((base+2121216).toBitVec+length.toBitVec) 1=some oldByte)
    (countSlot : Mem.loadInt data.dmem (base+2121184).toBitVec 8=some oldCount)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop
      (U8Result
        {data with
          dmem := Mem.storeInt
            (Mem.storeInt data.dmem ((base+2121216).toBitVec+length.toBitVec) 1 byte.toBitVec.toInt)
            (base+2121184).toBitVec 8 (length+1).toBitVec.toInt}
        (length+1)) 5 ⟨data,base+19⟩ := by
  let target := (base+2121216).toBitVec+length.toBitVec
  let byteMemory := Mem.storeInt data.dmem target 1 byte.toBitVec.toInt
  have byteFrame : ∀ address, owned address → byteMemory.get? address=data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index bounded
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using byteDisjoint address member
  have countFrame : ∀ address, owned address →
      (Mem.storeInt byteMemory (base+2121184).toBitVec 8 (length+1).toBitVec.toInt).get? address=
        data.dmem.get? address := by
    intro address member
    rw [Mem.get?_storeInt_of_ne byteMemory _ address 8 _ (countDisjoint address member)]
    exact byteFrame address member
  have keptCount : Mem.loadInt byteMemory (base+2121184).toBitVec 8=some oldCount := by
    have unchanged : Mem.loadInt byteMemory (base+2121184).toBitVec 8=
        Mem.loadInt data.dmem (base+2121184).toBitVec 8 := by
      apply Mem.loadInt_congr
      intro index bounded
      apply Mem.get?_storeInt_of_ne
      intro byteIndex small
      have zero : byteIndex=0 := by omega
      subst byteIndex
      simpa only [BitVec.add_zero] using slotsDisjoint index bounded
    rw [unchanged]
    exact countSlot
  apply put_char_increment_exec execute executor data base stop 4 _ code (outside 19 (by decide))
  intro incremented incrementMemory incrementVectors incrementRegisters
  have incrementCode : BytesAt incremented.dmem base.toBitVec putCharBytes := by
    simpa only [incrementMemory] using code
  apply put_char_pointer_exec execute executor incremented base stop 3 _ incrementCode (outside 23 (by decide))
  intro prepared prepareMemory prepareVectors prepareRegisters
  have memory : prepared.dmem=data.dmem := prepareMemory.trans incrementMemory
  have vectors : prepared.zmms=data.zmms := prepareVectors.trans incrementVectors
  have registers : prepared.regs=
      {data.regs with rax := length+1,r8 := UInt64.ofBitVec (base+2121216).toBitVec} := by
    rw [prepareRegisters,incrementRegisters,countRegister]
  have preparedCode : BytesAt prepared.dmem base.toBitVec putCharBytes := by simpa only [memory] using code
  have address : (prepared.regs.r8+prepared.regs.rdx).toBitVec=target := by
    rw [registers,countRegister]
    rfl
  have value : prepared.regs.r9.toBitVec.take 8=byte.toBitVec := by
    simpa only [registers] using byteRegister
  apply put_char_store_exec execute executor prepared base stop oldByte 2 _ preparedCode (outside 30 (by decide))
    (by simpa only [address,memory] using byteSlot)
  intro stored storeMemory storeVectors storeRegisters
  have storedMemory : stored.dmem=byteMemory := by simpa only [address,value,memory] using storeMemory
  have storedRegisters : stored.regs=prepared.regs := storeRegisters
  have storedCode : BytesAt stored.dmem base.toBitVec putCharBytes := by
    rw [storedMemory]
    exact bytesAt_frame byteFrame codeOwned code
  apply put_char_count_exec execute executor stored base stop oldCount 1 _ storedCode (outside 34 (by decide))
    (by simpa only [storedMemory] using keptCount)
  intro counted countMemory countVectors countRegisters
  have resultMemory : counted.dmem=Mem.storeInt byteMemory (base+2121184).toBitVec 8
      (length+1).toBitVec.toInt := by
    simpa only [storedMemory,storedRegisters,registers] using countMemory
  have countedCode : BytesAt counted.dmem base.toBitVec putCharBytes := by
    rw [resultMemory]
    exact bytesAt_frame countFrame codeOwned code
  have stack : counted.regs.rsp=data.regs.rsp := by rw [countRegisters,storedRegisters,registers]
  have frame : ∀ address, owned address → counted.dmem.get? address=data.dmem.get? address := by
    simpa only [resultMemory] using countFrame
  have returned : Mem.loadInt counted.dmem counted.regs.rsp.toBitVec 8=some stop.toInt := by
    rw [stack,loadInt_frame _ 8 frame stackOwned]
    exact returnWord
  have completed := put_char_return_exec execute executor counted base stop countedCode (outside 41 (by decide)) returned
  apply runsWith_post_mono (fun final result => ?_) completed
  simpa only [U8Result,resultMemory,countRegisters,storedRegisters,registers,countVectors,
    storeVectors,vectors,target,byteMemory] using result

end Mochi.Machine.Mread.Syscall
