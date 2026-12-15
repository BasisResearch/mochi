import MochiMread.PutSliceLargePendingPrepare

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- All six actual pending-entry instructions select the first write or the empty continuation. -/
theorem put_slice_large_pending_entry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (pending : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[664,671,678,683,686,688,704] → base+.ofNat offset≠stop)
    (count : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some (pending.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := if pending.toNat=0 then data.regs.rax else 1,
        rdi := 1,rsi := UInt64.ofBitVec (base+2119808).toBitVec,rdx := pending} →
      runsWith execute stop post fuel ⟨current,base+(if pending.toNat=0 then 760 else 707)⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+664⟩ := by
  apply put_slice_large_pending_load_exec execute executor data base stop pending (fuel+5) post code
    (outside 664 (by decide)) count
  intro loaded loadMemory loadVectors loadRegisters
  have loadCode : BytesAt loaded.dmem base.toBitVec readerPutSliceBytes := by simpa only [loadMemory] using code
  apply put_slice_large_pending_pointer_exec execute executor loaded base stop (fuel+4) post loadCode
    (outside 671 (by decide))
  intro pointed pointerMemory pointerVectors pointerRegisters
  have pointerCode : BytesAt pointed.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [pointerMemory,loadMemory] using code
  apply put_slice_large_pending_guard_exec execute executor pointed base stop (fuel+1) post pointerCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega)
  intro guarded guardMemory guardVectors guardRegisters
  have guardCode : BytesAt guarded.dmem base.toBitVec readerPutSliceBytes := by
    simpa only [guardMemory,pointerMemory,loadMemory] using code
  by_cases empty : pending.toNat=0
  · simp only [pointerRegisters,loadRegisters,empty,↓reduceIte]
    refine runsWith_reader_scalar_step executor (outside 688 (by decide))
      (put_slice_large_scalar_fetch_688 _ base guardCode) ?_
    simp_mmap_at
    have next := resume
    simp only [empty,↓reduceIte] at next
    apply next
    · exact guardMemory.trans (pointerMemory.trans loadMemory)
    · exact guardVectors.trans (pointerVectors.trans loadVectors)
    · rw [guardRegisters,pointerRegisters,loadRegisters]
  · simp only [pointerRegisters,loadRegisters,empty,↓reduceIte]
    apply put_slice_large_pending_number_exec execute executor guarded base stop fuel post guardCode
      (outside 704 (by decide))
    intro numbered numberMemory numberVectors numberRegisters
    have next := resume
    simp only [empty,↓reduceIte] at next
    apply next
    · exact numberMemory.trans (guardMemory.trans (pointerMemory.trans loadMemory))
    · exact numberVectors.trans (guardVectors.trans (pointerVectors.trans loadVectors))
    · rw [numberRegisters,guardRegisters,pointerRegisters,loadRegisters]

end Mochi.Machine.Mread
