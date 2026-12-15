import MochiMread.PutSliceBufferedFullStart

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- After a flush, the actual remaining copy writes the exact represented bytes and count before its native epilogue. -/
theorem put_slice_flushed_copy_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (retained owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (selected : ByteArray) (old : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (source : BytesAt data.dmem data.regs.r8.toBitVec selected.toList)
    (sourceOwned : ∀ index, index<selected.size → owned (data.regs.r8.toBitVec+BitVec.ofNat 64 index))
    (countOwned : ∀ index, index<8 → owned ((base+2119776).toBitVec+BitVec.ofNat 64 index))
    (retainedOwned : ∀ address, retained address → owned address)
    (destinationDisjoint : ∀ address, owned address → ∀ index, index<selected.size →
      address≠(base+2119808).toBitVec+BitVec.ofNat 64 index)
    (countDisjoint : ∀ address, retained address → ∀ index, index<8 →
      address≠(base+2119776).toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat,
      offset∈[304,306,310,320,325,329,333,336,338,341,348,351] → base+Int64.ofNat offset≠stop)
    (count : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some old)
    (buffer : data.regs.r10=UInt64.ofBitVec (base+2119808).toBitVec)
    (sizeEq : data.regs.rcx.toNat=selected.size)
    (allCopied : data.regs.r9=data.regs.rcx) (empty : data.regs.rdx=0)
    (positive : 0<selected.size) (bounded : selected.size≤65536)
    (writable : ∀ index, index<selected.size → ∃ previous : Int,
      Mem.loadInt data.dmem ((base+2119808).toBitVec+BitVec.ofNat 64 index) 1=some previous)
    (resume : ∀ current : MachineData,
      (∀ address, retained address → current.dmem.get? address=data.dmem.get? address) →
      current.zmms=data.zmms →
      WordFrame {data with dmem := current.dmem} current →
      current.regs.rax=data.regs.rcx →
      Mem.loadInt current.dmem (base+2119776).toBitVec 8=some (selected.size : Int) →
      BytesAt current.dmem (base+2119808).toBitVec selected.toList →
      runsWith execute stop post fuel ⟨current,base+631⟩) :
    runsWith execute stop post (fuel+7+5*selected.size) ⟨data,base+304⟩ := by
  rw [←sizeEq]
  apply put_slice_copy_chunk_exec execute executor owned data base stop old
    (fun index => selected.toList[index]!) fuel post code codeOwned
    (by simpa only [sizeEq] using sourceOwned) countOwned
    (by simpa only [sizeEq,empty,show (0 : UInt64).toBitVec=0#64 by rfl,BitVec.add_zero] using destinationDisjoint)
    outside count buffer (by rw [sizeEq]; exact positive)
    (by
      intro index inside
      exact put_slice_source_load data.dmem data.regs.r8.toBitVec selected.toList source index
        (by simpa only [Mochi.Impl.BA.length_toList,←sizeEq] using inside))
    (by simpa only [sizeEq,empty,show (0 : UInt64).toBitVec=0#64 by rfl,BitVec.add_zero] using writable)
  intro copied current copiedFrame copiedVectors copiedRegs copiedBytes finalMemory finalVectors finalRegs
  simp only [allCopied,ite_true]
  have storeMemory : current.dmem=Mem.storeInt copied.dmem (base+2119776).toBitVec 8
      data.regs.rcx.toBitVec.toInt := by
    simpa only [empty,UInt64.add_zero] using finalMemory
  have outputBytes : BytesAt copied.dmem (base+2119808).toBitVec selected.toList := by
    apply put_slice_bytes_of_loads
    intro index inside
    have value := copiedBytes index (by simpa only [Mochi.Impl.BA.length_toList,←sizeEq] using inside)
    simpa only [empty,show (0 : UInt64).toBitVec=0#64 by rfl,BitVec.add_zero] using value
  apply resume current
  · intro address member
    rw [storeMemory]
    exact (Mem.get?_storeInt_of_ne copied.dmem (base+2119776).toBitVec address 8
      data.regs.rcx.toBitVec.toInt (countDisjoint address member)).trans
        (copiedFrame address (retainedOwned address member))
  · exact finalVectors
  · refine ⟨rfl,finalVectors,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals rw [finalRegs,copiedRegs]
  · rw [finalRegs,copiedRegs]
  · rw [storeMemory]
    have loaded := load_stored_u64 copied.dmem (base+2119776).toBitVec data.regs.rcx.toBitVec
    change Mem.loadInt (Mem.storeInt copied.dmem (base+2119776).toBitVec 8
      data.regs.rcx.toBitVec.toInt) (base+2119776).toBitVec 8=some (data.regs.rcx.toNat : Int) at loaded
    simpa only [sizeEq] using loaded
  · rw [storeMemory]
    exact put_slice_count_store_buffer copied.dmem base data.regs.rcx.toBitVec.toInt selected.toList
      (by simpa only [Mochi.Impl.BA.length_toList] using bounded) outputBytes

end Mochi.Machine.Mread
