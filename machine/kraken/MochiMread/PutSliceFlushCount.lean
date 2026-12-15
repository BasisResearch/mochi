import MochiMread.PutSliceFlushChunk

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The native count store and remaining-length branch account for a possibly partial chunk. -/
theorem put_slice_count_dispatch_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset∈[338,341,348,351] → base+Int64.ofNat offset≠stop)
    (writable : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some old)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2119776).toBitVec 8
        (data.regs.rcx+data.regs.rdx).toBitVec.toInt →
      current.zmms=data.zmms →
      current.regs={data.regs with
        rdx := data.regs.rcx+data.regs.rdx,
        r9 := data.regs.r9-data.regs.rcx} →
      runsWith execute stop post fuel
        ⟨current,base+(if data.regs.r9=data.regs.rcx then 631 else 357)⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+338⟩ := by
  apply put_slice_small_count_add_exec execute executor data base stop (fuel+3) post code
    (outside 338 (by decide))
  intro added addMemory addVectors addRegisters
  apply put_slice_small_count_store_exec execute executor added base stop old (fuel+2) post
    (by simpa only [addMemory] using code) (outside 341 (by decide))
    (by simpa only [addMemory] using writable)
  intro stored storeMemory storeVectors storeRegisters
  have codeAfter : BytesAt stored.dmem base.toBitVec readerPutSliceBytes := by
    rw [storeMemory,addMemory]
    intro i inside
    have retained := Mem.get?_storeInt_of_ne data.dmem (base+2119776).toBitVec
      (base.toBitVec+BitVec.ofNat 64 i) 8 added.regs.rdx.toBitVec.toInt
      (fun j small => put_slice_count_code_disjoint base i j
        (by simpa only [show readerPutSliceBytes.length=837 by rfl] using inside) small)
    exact retained.trans (code i inside)
  apply put_slice_remainder_dispatch_exec execute executor stored base stop fuel post codeAfter
    ⟨outside 348 (by decide),outside 351 (by decide)⟩
  intro finished finishMemory finishVectors finishRegisters
  have next := resume finished
  simp only [storeRegisters,addRegisters] at finishRegisters ⊢
  apply next
  · simpa only [storeMemory,addMemory,addRegisters] using finishMemory
  · exact finishVectors.trans (storeVectors.trans addVectors)
  · exact finishRegisters

end Mochi.Machine.Mread
