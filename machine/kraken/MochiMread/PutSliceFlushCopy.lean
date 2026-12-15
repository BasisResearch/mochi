import MochiMread.PutSliceFlushCopyBytes

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- A native copy chunk accounts for every byte and dispatches its exact remaining input.
The old count word is merely readable, as required after an inline flush. -/
theorem put_slice_copy_chunk_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (old : Int)
    (source : Nat → UInt8) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : ∀ index, index<data.regs.rcx.toNat → owned (data.regs.r8.toBitVec+BitVec.ofNat 64 index))
    (countOwned : ∀ index, index<8 → owned ((base+2119776).toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index<data.regs.rcx.toNat →
      address≠(base+2119808).toBitVec+data.regs.rdx.toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat,
      offset∈[304,306,310,320,325,329,333,336,338,341,348,351] → base+Int64.ofNat offset≠stop)
    (count : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some old)
    (buffer : data.regs.r10=UInt64.ofBitVec (base+2119808).toBitVec)
    (positive : 0<data.regs.rcx.toNat)
    (readable : ∀ index, index<data.regs.rcx.toNat →
      Mem.loadInt data.dmem (data.regs.r8.toBitVec+BitVec.ofNat 64 index) 1=some ((source index).toNat : Int))
    (writable : ∀ index, index<data.regs.rcx.toNat → ∃ previous : Int,
      Mem.loadInt data.dmem ((base+2119808).toBitVec+data.regs.rdx.toBitVec+BitVec.ofNat 64 index) 1=some previous)
    (resume : ∀ copied current : MachineData,
      (∀ address, owned address → copied.dmem.get? address=data.dmem.get? address) →
      copied.zmms=data.zmms →
      copied.regs={data.regs with
        rax := data.regs.rcx,
        rsi := copied.regs.rsi,
        rdi := UInt64.ofBitVec ((base+2119808).toBitVec+data.regs.rdx.toBitVec)} →
      (∀ index, index<data.regs.rcx.toNat → Mem.loadInt copied.dmem
        ((base+2119808).toBitVec+data.regs.rdx.toBitVec+BitVec.ofNat 64 index) 1=some ((source index).toNat : Int)) →
      current.dmem=Mem.storeInt copied.dmem (base+2119776).toBitVec 8
        (data.regs.rcx+data.regs.rdx).toBitVec.toInt →
      current.zmms=data.zmms →
      current.regs={copied.regs with
        rdx := data.regs.rcx+data.regs.rdx,
        r9 := data.regs.r9-data.regs.rcx} →
      runsWith execute stop post fuel
        ⟨current,base+(if data.regs.r9=data.regs.rcx then 631 else 357)⟩) :
    runsWith execute stop post (fuel+7+5*data.regs.rcx.toNat) ⟨data,base+304⟩ := by
  rw [show fuel+7+5*data.regs.rcx.toNat=(fuel+4)+3+5*data.regs.rcx.toNat by omega]
  apply put_slice_copy_bytes_exec execute executor owned data base stop source (fuel+4) post
    code codeOwned sourceOwned disjoint (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega) buffer positive readable writable
  intro copied copiedRAM copiedVectors copiedRegs copiedBytes
  have copiedLength : copied.regs.rcx=data.regs.rcx := by rw [copiedRegs]
  have copiedPending : copied.regs.rdx=data.regs.rdx := by rw [copiedRegs]
  have copiedRemaining : copied.regs.r9=data.regs.r9 := by rw [copiedRegs]
  have copiedCode := bytesAt_frame copiedRAM codeOwned code
  have copiedCount : Mem.loadInt copied.dmem (base+2119776).toBitVec 8=some old := by
    rw [loadInt_frame _ 8 copiedRAM countOwned]
    exact count
  apply put_slice_count_dispatch_exec execute executor copied base stop old fuel post copiedCode (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega) copiedCount
  intro current finalMemory finalVectors finalRegisters
  have next := resume copied current copiedRAM copiedVectors copiedRegs copiedBytes
  simp only [copiedLength,copiedRemaining,copiedPending] at finalMemory finalRegisters ⊢
  apply next finalMemory (finalVectors.trans copiedVectors)
  simpa only [copiedLength] using finalRegisters

end Mochi.Machine.Mread
