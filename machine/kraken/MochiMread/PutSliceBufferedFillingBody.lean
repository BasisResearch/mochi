import MochiMread.PutSliceBufferedSplit

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The actual capacity calculation, first byte loop, count store and source advance fill a partial buffer and enter its native flush. -/
theorem put_slice_filling_body_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (old : Int)
    (source : Nat → UInt8) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : ∀ index, index<65536-data.regs.rdx.toNat →
      owned (data.regs.r8.toBitVec+BitVec.ofNat 64 index))
    (countOwned : ∀ index, index<8 → owned ((base+2119776).toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index<65536-data.regs.rdx.toNat →
      address≠(base+2119808).toBitVec+data.regs.rdx.toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat,
      offset∈[280,285,292,295,298,302,304,306,310,320,325,329,333,336,338,341,348,351,357,360,367] →
        base+Int64.ofNat offset≠stop)
    (count : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some old)
    (short : data.regs.rdx.toNat<65536) (overflow : 65536-data.regs.rdx.toNat<data.regs.r9.toNat)
    (readable : ∀ index, index<65536-data.regs.rdx.toNat →
      Mem.loadInt data.dmem (data.regs.r8.toBitVec+BitVec.ofNat 64 index) 1=some ((source index).toNat : Int))
    (writable : ∀ index, index<65536-data.regs.rdx.toNat → ∃ previous : Int,
      Mem.loadInt data.dmem ((base+2119808).toBitVec+data.regs.rdx.toBitVec+BitVec.ofNat 64 index) 1=some previous)
    (resume : ∀ copied current : MachineData,
      (∀ address, owned address → copied.dmem.get? address=data.dmem.get? address) →
      copied.zmms=data.zmms →
      copied.regs={data.regs with
        rax := UInt64.ofNat (65536-data.regs.rdx.toNat),
        rcx := UInt64.ofNat (65536-data.regs.rdx.toNat),
        rsi := copied.regs.rsi,
        rdi := UInt64.ofBitVec ((base+2119808).toBitVec+data.regs.rdx.toBitVec),
        r10 := UInt64.ofBitVec (base+2119808).toBitVec} →
      (∀ index, index<65536-data.regs.rdx.toNat → Mem.loadInt copied.dmem
        ((base+2119808).toBitVec+data.regs.rdx.toBitVec+BitVec.ofNat 64 index) 1=some ((source index).toNat : Int)) →
      current.dmem=Mem.storeInt copied.dmem (base+2119776).toBitVec 8 (65536#64).toInt →
      current.zmms=data.zmms →
      current.regs={copied.regs with
        rdx := 65536,
        r9 := data.regs.r9-UInt64.ofNat (65536-data.regs.rdx.toNat),
        r8 := UInt64.ofNat (65536-data.regs.rdx.toNat)+data.regs.r8} →
      runsWith execute stop post fuel ⟨current,base+392⟩) :
    runsWith execute stop post (fuel+16+5*(65536-data.regs.rdx.toNat)) ⟨data,base+280⟩ := by
  rw [show fuel+16+5*(65536-data.regs.rdx.toNat)=(fuel+10+5*(65536-data.regs.rdx.toNat))+6 by omega]
  apply put_slice_chunk_exec execute executor data base stop (fuel+10+5*(65536-data.regs.rdx.toNat))
    post code (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega) short
  intro chunk chunkMemory chunkVectors chunkRegisters
  have chunkRegs : chunk.regs={data.regs with
      rcx := UInt64.ofNat (65536-data.regs.rdx.toNat),
      r10 := UInt64.ofBitVec (base+2119808).toBitVec} := by
    simpa only [Nat.min_eq_right (show 65536-data.regs.rdx.toNat≤data.regs.r9.toNat by omega)] using chunkRegisters
  have capacity : chunk.regs.rcx.toNat=65536-data.regs.rdx.toNat := by
    rw [chunkRegs]
    exact put_slice_capacity_nat data.regs.rdx short
  rw [show fuel+10+5*(65536-data.regs.rdx.toNat)=(fuel+7)+3+5*chunk.regs.rcx.toNat by rw [capacity]]
  apply put_slice_copy_bytes_exec execute executor owned chunk base stop source (fuel+7) post
    (by simpa only [chunkMemory] using code) codeOwned
    (by simpa only [chunkRegs,put_slice_capacity_nat data.regs.rdx short] using sourceOwned)
    (by simpa only [chunkRegs,put_slice_capacity_nat data.regs.rdx short] using disjoint)
    (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
    (by rw [chunkRegs]) (by rw [capacity]; omega)
    (by simpa only [chunkMemory,chunkRegs,put_slice_capacity_nat data.regs.rdx short] using readable)
    (by simpa only [chunkMemory,chunkRegs,put_slice_capacity_nat data.regs.rdx short] using writable)
  intro copied copiedFrame copiedVectors copiedRegisters copiedBytes
  have copiedRAM : ∀ address, owned address → copied.dmem.get? address=data.dmem.get? address := by
    intro address member
    rw [copiedFrame address member,chunkMemory]
  have copiedRegs : copied.regs={data.regs with
      rax := UInt64.ofNat (65536-data.regs.rdx.toNat),
      rcx := UInt64.ofNat (65536-data.regs.rdx.toNat),
      rsi := copied.regs.rsi,
      rdi := UInt64.ofBitVec ((base+2119808).toBitVec+data.regs.rdx.toBitVec),
      r10 := UInt64.ofBitVec (base+2119808).toBitVec} := by
    simpa only [chunkRegs] using copiedRegisters
  have copiedLength : copied.regs.rcx=UInt64.ofNat (65536-data.regs.rdx.toNat) := by rw [copiedRegs]
  have copiedPending : copied.regs.rdx=data.regs.rdx := by rw [copiedRegs]
  have copiedRemaining : copied.regs.r9=data.regs.r9 := by rw [copiedRegs]
  have copiedPointer : copied.regs.r8=data.regs.r8 := by rw [copiedRegs]
  have codeAfter := bytesAt_frame copiedRAM codeOwned code
  have countAfter : Mem.loadInt copied.dmem (base+2119776).toBitVec 8=some old := by
    rw [loadInt_frame _ 8 copiedRAM countOwned]
    exact count
  apply put_slice_filling_finish_exec execute executor copied base stop old fuel post codeAfter (by
    intro offset member
    apply outside offset
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega) countAfter
    (by
      intro equal
      have numbers := congrArg UInt64.toNat equal
      rw [copiedRemaining,copiedLength,put_slice_capacity_nat data.regs.rdx short] at numbers
      omega)
    (by rw [copiedLength,copiedPending]; exact put_slice_filled_count data.regs.rdx short)
  intro current finalMemory finalVectors finalRegisters
  apply resume copied current copiedRAM (copiedVectors.trans chunkVectors) copiedRegs
  · simpa only [chunkRegs,put_slice_capacity_nat data.regs.rdx short] using copiedBytes
  · exact finalMemory
  · exact finalVectors.trans (copiedVectors.trans chunkVectors)
  · simpa only [copiedLength,copiedRemaining,copiedPointer] using finalRegisters

end Mochi.Machine.Mread
