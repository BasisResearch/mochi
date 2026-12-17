import MochiMread.TextPackedRawInputs

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The actual packed raw text entry composes with both complete positive slice strategies. -/
theorem text_packed_raw_positive_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld) (count : Nat)
    (entry : TextPackedRawEntryInputs owned data base size payload)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceAdvisedBufferedInputs retained owned (textPackedRawData data size payload)
        (base+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textPackedRawData data size payload)
        (base+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textPackedRawData data size payload)
      (base+Int64.ofInt (-1568)) tables.obj)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData (textPackedRawData data size payload)).dmem
        (base+Int64.ofInt (-1568)+2119552).toBitVec 8
        ((textPackedRawData data size payload).regs.rcx+counter).toBitVec.toInt)
      (base+Int64.ofInt (-1568)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofInt (-1568)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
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
  have currentInputs : PutSliceAdvisedBufferedInputs retained owned current (base+Int64.ofInt (-1568))
      stop tables.obj pending counter ∨ PutSliceAdvisedLargeInputs retained owned current
      (base+Int64.ofInt (-1568)) stop tables.obj pending counter :=
    inputs.elim (fun input => Or.inl (input.congr memory registers))
      (fun input => Or.inr (input.congr memory registers))
  have currentSeparate : PutSliceSourceCountSeparate current (base+Int64.ofInt (-1568)) tables.obj := by
    simpa only [PutSliceSourceCountSeparate,registers] using separate
  have prologueMemory := text_slice_prologue_memory memory registers
  have currentMaps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData current).dmem (base+Int64.ofInt (-1568)+2119552).toBitVec 8
        (current.regs.rcx+counter).toBitVec.toInt) (base+Int64.ofInt (-1568)) count := by
    simpa only [prologueMemory,registers] using maps
  have completed := text_slice_positive_world retained owned current (base+Int64.ofInt (-1568)) stop
    tables.obj pending counter initial count currentInputs currentSeparate currentMaps admission
  have frame : StringFrame retained data current := ready.callerFrame
    (fun address member => entry.savesSeparate address (subset address member))
    (fun address member => entry.localsSeparate address (subset address member))
  apply eventually_weaken textMachine _ _ _ ?_ completed
  intro final result
  apply text_raw_advised_result frame (by rw [registers]; rfl) (by rw [registers]; rfl) ?_ result
  simpa only [registers,textPackedRawData] using ready.2.2.2

theorem text_packed_raw_positive_safe (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld) (count : Nat)
    (entry : TextPackedRawEntryInputs owned data base size payload)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceAdvisedBufferedInputs retained owned (textPackedRawData data size payload)
        (base+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textPackedRawData data size payload)
        (base+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textPackedRawData data size payload)
      (base+Int64.ofInt (-1568)) tables.obj)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData (textPackedRawData data size payload)).dmem
        (base+Int64.ofInt (-1568)+2119552).toBitVec 8
        ((textPackedRawData data size payload).regs.rcx+counter).toBitVec.toInt)
      (base+Int64.ofInt (-1568)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofInt (-1568)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix textMachine
      (TextRawResult retained data (base+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending) steps
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_packed_raw_positive_world retained owned data base stop tables size payload counter pending initial count
    entry subset inputs separate maps admission)

theorem text_packed_raw_positive_witness (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (tables : Mochi.Disk.R2.Read.T) (size payload counter : UInt64)
    (pending : ByteArray) (initial : OutputWorld) (count : Nat)
    (entry : TextPackedRawEntryInputs owned data base size payload)
    (subset : ∀ address, retained address → owned address)
    (inputs : PutSliceAdvisedBufferedInputs retained owned (textPackedRawData data size payload)
        (base+Int64.ofInt (-1568)) stop tables.obj pending counter ∨
      PutSliceAdvisedLargeInputs retained owned (textPackedRawData data size payload)
        (base+Int64.ofInt (-1568)) stop tables.obj pending counter)
    (separate : PutSliceSourceCountSeparate (textPackedRawData data size payload)
      (base+Int64.ofInt (-1568)) tables.obj)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData (textPackedRawData data size payload)).dmem
        (base+Int64.ofInt (-1568)+2119552).toBitVec 8
        ((textPackedRawData data size payload).regs.rcx+counter).toBitVec.toInt)
      (base+Int64.ofInt (-1568)) count)
    (admission : ∀ cpu : MachineData, ∀ output : OutputWorld, ∀ offset : Nat,
      offset∈[209,419,707,729,751,793,828] → ∃ input : Input OutputWorld,
        input.state=⟨cpu,base+Int64.ofInt (-1568)+Int64.ofNat offset⟩ ∧
        input.pending=output ∧ Admitted input) :
    ∃ final : WorldState ProcessWorld,
      (TextRawResult retained data (base+Int64.ofInt (-1568)) stop tables
        (textPackedWordsData data).regs.rdx.toNat (textPackedWordsData data).regs.r9.toNat initial pending) final :=
  text_eventually_witness _ _ (text_packed_raw_positive_world retained owned data base stop tables size payload counter pending initial count
    entry subset inputs separate maps admission)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_packed_raw_positive_world
#print axioms Mochi.Machine.Mread.text_packed_raw_positive_safe
#print axioms Mochi.Machine.Mread.text_packed_raw_positive_witness
