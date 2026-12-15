import MochiMread.PutSliceSmallCount

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The native count ADD, store, remainder SUB and branch complete a fully copied buffered chunk. -/
theorem put_slice_small_count_complete_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : ∀ offset : Nat, offset ∈ [338,341,348,351] → base+Int64.ofNat offset≠stop)
    (writable : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some old)
    (allCopied : data.regs.r9=data.regs.rcx)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt data.dmem (base+2119776).toBitVec 8
        (data.regs.rcx+data.regs.rdx).toBitVec.toInt →
      current.zmms=data.zmms →
      current.regs={data.regs with rdx := data.regs.rcx+data.regs.rdx,r9 := 0} →
      runsWith execute stop post fuel ⟨current,base+631⟩) :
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
  apply put_slice_small_finish_exec execute executor stored base stop fuel post codeAfter
    ⟨outside 348 (by decide),outside 351 (by decide)⟩
    (by simpa only [storeRegisters,addRegisters] using allCopied)
  intro finished finishMemory finishVectors finishRegisters
  apply resume finished
  · simpa only [storeMemory,addMemory,addRegisters] using finishMemory
  · exact finishVectors.trans (storeVectors.trans addVectors)
  · rw [finishRegisters,storeRegisters,addRegisters]

/-- The admitted pure action is exactly the old byte-array extraction and append. -/
theorem put_slice_good_spec (bytes output : ByteArray) (offset length : Nat)
    (lengthBound : length≤bytes.size) (offsetBound : offset≤bytes.size-length) :
    (Mochi.Disk.R2.Read.putSlice bytes offset length).run output=
      (Except.ok (),output++bytes.extract offset (offset+length)) := by
  simp [Mochi.Disk.R2.Read.putSlice,Mochi.Disk.R2.Read.put,
    show ¬length>bytes.size by omega,show ¬offset>bytes.size-length by omega]
  rfl

end Mochi.Machine.Mread
