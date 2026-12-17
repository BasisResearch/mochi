import MochiMread.TextPackedRawChunks

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- The admitted empty slice preserves its represented pending buffer and the original touched counter. -/
theorem text_slice_zero_buffered_world (retained owned : BitVec 64 → Prop) (data : MachineData)
    (base stop : Int64) (counter : UInt64) (bytes pending : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceZeroInputs owned data base stop counter)
    (sizeEq : bytes.size=data.regs.rsi.toNat)
    (subset : ∀ address, retained address → owned address)
    (countOwned : ∀ index, index<8 → owned ((base+2119776).toBitVec+BitVec.ofNat 64 index))
    (bufferOwned : ∀ index, index<pending.size → owned ((base+2119808).toBitVec+BitVec.ofNat 64 index))
    (countWord : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some (pending.size : Int))
    (pendingAt : BytesAt data.dmem (base+2119808).toBitVec pending.toList)
    (pendingBound : pending.size≤65536) :
    Eventually textMachine (AdvisedBoundedSliceResult retained data base stop bytes pending counter initial)
      ⟨⟨data,base⟩,⟨initial,none⟩⟩ := by
  have completed := text_slice_zero_world owned data base stop counter bytes (initial.stdout++pending)
    initial inputs sizeEq
  apply eventually_weaken textMachine _ _ _ ?_ completed
  rintro final ⟨position,⟨action,returned,vectors⟩,world⟩
  have caller : ByteReturn retained data counter.toUInt8 final.cpu :=
    ⟨returned.value,(fun address member => returned.memory address (subset address member)),
      returned.stack,returned.rbx,returned.rbp,returned.r12,returned.r13,returned.r14,returned.r15⟩
  have native : BufferedSliceReturn retained data base pending counter.toNat final.cpu := by
    refine ⟨⟨counter.toUInt8,caller⟩,vectors,?_,?_,?_⟩
    · rw [loadInt_frame (base+2119776).toBitVec 8 returned.memory countOwned]
      exact countWord
    · rw [loadInt_frame (base+2119552).toBitVec 8 returned.memory inputs.counterOwned]
      exact inputs.counterWord
    · apply bytesAt_frame returned.memory _ pendingAt
      intro index inside
      apply bufferOwned index
      simpa only [Mochi.Impl.BA.length_toList] using inside
  have touched : (if (data.regs.rcx+counter).toNat≤262143 then
      (data.regs.rcx+counter).toNat else 0)=counter.toNat := by
    simp only [inputs.empty,UInt64.zero_add,inputs.counterBound,↓reduceIte]
  refine Or.inl ⟨pending,pendingBound,position,?_,?_,?_,?_⟩
  · change final.world.status=none
    rw [world]
  · simpa only [touched] using native
  · simpa only [world] using action
  · change final.world.output.stderr=initial.stderr
    rw [world]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_slice_zero_buffered_world
