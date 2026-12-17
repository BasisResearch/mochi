import MochiMread.TextSliceZeroBuffered

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The packed raw entry and the empty slice return preserve every represented pending byte. -/
theorem text_packed_raw_zero_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    (entry : TextPackedRawEntryInputs owned data base size payload)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceZeroInputs owned (textPackedRawData data size payload)
      (base+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=(textPackedRawData data size payload).regs.rsi.toNat)
    (countOwned : ∀ index, index<8 →
      owned ((base+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned ((base+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textPackedRawData data size payload).dmem
      (base+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textPackedRawData data size payload).dmem
      (base+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    Eventually textMachine
      (TextRawResult retained data (base+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  apply eventually_trans textMachine _ _ _ (entry.prefixWorld tables initial)
  rintro ⟨⟨current,pc⟩,output⟩ ⟨position,ready,sameWorld⟩
  change pc=base+Int64.ofInt (-1568) at position
  subst pc
  change output=⟨initial,none⟩ at sameWorld
  subst output
  have memory : current.dmem=(textPackedRawData data size payload).dmem := ready.1
  have registers : current.regs=(textPackedRawData data size payload).regs := ready.2.2.1
  have currentInputs := inputs.congr memory registers
  have currentSize : tables.obj.size=current.regs.rsi.toNat := by simpa only [registers] using sizeEq
  have currentCount : Mem.loadInt current.dmem (base+Int64.ofInt (-1568)+2119776).toBitVec 8=
      some (pending.size : Int) := by simpa only [memory] using countWord
  have currentPending : BytesAt current.dmem (base+Int64.ofInt (-1568)+2119808).toBitVec pending.toList := by
    simpa only [memory] using pendingAt
  have completed := text_slice_zero_buffered_world retained owned current (base+Int64.ofInt (-1568))
    stop counter tables.obj pending initial currentInputs currentSize subset countOwned bufferOwned
    currentCount currentPending pendingBound
  have frame : StringFrame retained data current := ready.callerFrame
    (fun address member => entry.savesSeparate address (subset address member))
    (fun address member => entry.localsSeparate address (subset address member))
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  apply text_raw_advised_result frame (by rw [registers]; rfl) (by rw [registers]; rfl) ?_ result
  simpa only [registers,textPackedRawData] using ready.2.2.2

theorem text_packed_raw_zero_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    (entry : TextPackedRawEntryInputs owned data base size payload)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceZeroInputs owned (textPackedRawData data size payload)
      (base+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=(textPackedRawData data size payload).regs.rsi.toNat)
    (countOwned : ∀ index, index<8 →
      owned ((base+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned ((base+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textPackedRawData data size payload).dmem
      (base+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textPackedRawData data size payload).dmem
      (base+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    ∀ steps, safePrefix textMachine
      (TextRawResult retained data (base+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_raw_zero_world retained owned data base stop tables size payload counter pending initial
    entry subset inputs sizeEq countOwned bufferOwned countWord pendingAt pendingBound)

theorem text_packed_raw_zero_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld)
    (entry : TextPackedRawEntryInputs owned data base size payload)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceZeroInputs owned (textPackedRawData data size payload)
      (base+Int64.ofInt (-1568)) stop counter)
    (sizeEq : tables.obj.size=(textPackedRawData data size payload).regs.rsi.toNat)
    (countOwned : ∀ index, index<8 →
      owned ((base+Int64.ofInt (-1568)+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size →
      owned ((base+Int64.ofInt (-1568)+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt (textPackedRawData data size payload).dmem
      (base+Int64.ofInt (-1568)+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt (textPackedRawData data size payload).dmem
      (base+Int64.ofInt (-1568)+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    ∃ final : WorldState ProcessWorld,
      (TextRawResult retained data (base+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending) final :=
  text_eventually_witness _ _ (text_packed_raw_zero_world retained owned data base stop tables size payload counter pending initial
    entry subset inputs sizeEq countOwned bufferOwned countWord pendingAt pendingBound)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_packed_raw_zero_world
#print axioms Mochi.Machine.Mread.text_packed_raw_zero_safe
#print axioms Mochi.Machine.Mread.text_packed_raw_zero_witness
