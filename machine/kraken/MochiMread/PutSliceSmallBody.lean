import MochiMread.PutSliceSmallCountComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- A positive slice that fits the pending buffer executes its actual guards, byte loop and final count store. -/
theorem put_slice_small_body_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (pending : UInt64)
    (source : Nat → UInt8) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : ∀ index, index<data.regs.r9.toNat → owned (data.regs.r8.toBitVec+BitVec.ofNat 64 index))
    (countOwned : ∀ index, index<8 → owned ((base+2119776).toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index<data.regs.r9.toNat →
      address≠(base+2119808).toBitVec+pending.toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat,
      offset ∈ [235,242,248,251,257,264,271,278,280,285,292,295,298,302,304,306,310,320,325,329,333,336,338,341,348,351] →
      base+Int64.ofNat offset≠stop)
    (count : Mem.loadInt data.dmem (base+2119776).toBitVec 8=some (pending.toNat : Int))
    (short : pending.toNat<65536) (bounded : data.regs.r9.toNat≤32767)
    (positive : data.regs.r9≠0) (fits : data.regs.r9.toNat≤65536-pending.toNat)
    (readable : ∀ index, index<data.regs.r9.toNat →
      Mem.loadInt data.dmem (data.regs.r8.toBitVec+BitVec.ofNat 64 index) 1=some ((source index).toNat : Int))
    (writable : ∀ index, index<data.regs.r9.toNat → ∃ old : Int,
      Mem.loadInt data.dmem ((base+2119808).toBitVec+pending.toBitVec+BitVec.ofNat 64 index) 1=some old)
    (resume : ∀ copied current : MachineData,
      (∀ address, owned address → copied.dmem.get? address=data.dmem.get? address) →
      copied.zmms=data.zmms →
      copied.regs={data.regs with
        rax := data.regs.r9,
        rcx := data.regs.r9,
        rdx := pending,
        rsi := copied.regs.rsi,
        rdi := UInt64.ofBitVec ((base+2119808).toBitVec+pending.toBitVec),
        r10 := UInt64.ofBitVec (base+2119808).toBitVec} →
      (∀ index, index<data.regs.r9.toNat → Mem.loadInt copied.dmem
        ((base+2119808).toBitVec+pending.toBitVec+BitVec.ofNat 64 index) 1=some ((source index).toNat : Int)) →
      current.dmem=Mem.storeInt copied.dmem (base+2119776).toBitVec 8 (data.regs.r9+pending).toBitVec.toInt →
      current.zmms=data.zmms →
      current.regs={copied.regs with rdx := data.regs.r9+pending,r9 := 0} →
      runsWith execute stop post fuel ⟨current,base+631⟩) :
    runsWith execute stop post (fuel+21+5*data.regs.r9.toNat) ⟨data,base+235⟩ := by
  rw [show fuel+21+5*data.regs.r9.toNat=(fuel+17+5*data.regs.r9.toNat)+4 by omega]
  apply put_slice_small_length_exec execute executor data base stop (fuel+17+5*data.regs.r9.toNat) post
    code (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega) bounded positive
  intro sized sizeMemory sizeVectors sizeRegisters
  rw [show fuel+17+5*data.regs.r9.toNat=(fuel+13+5*data.regs.r9.toNat)+4 by omega]
  apply put_slice_small_buffer_entry_exec execute executor sized base stop pending
    (fuel+13+5*data.regs.r9.toNat) post
    (by simpa only [sizeMemory] using code)
    (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
    (by simpa only [sizeMemory] using count) short
  intro entered entryMemory entryVectors entryRegisters
  have entryRAM : entered.dmem=data.dmem := entryMemory.trans sizeMemory
  have entryRegs : entered.regs={data.regs with rdx := pending,r10 := UInt64.ofBitVec (base+2119808).toBitVec} := by
    rw [entryRegisters,sizeRegisters]
  rw [show fuel+13+5*data.regs.r9.toNat=(fuel+7+5*data.regs.r9.toNat)+6 by omega]
  apply put_slice_small_chunk_exec execute executor entered base stop (fuel+7+5*data.regs.r9.toNat) post
    (by simpa only [entryRAM] using code)
    (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
    (by simpa only [entryRegs] using short) (by simpa only [entryRegs] using fits)
  intro chunk chunkMemory chunkVectors chunkRegisters
  have chunkRAM : chunk.dmem=data.dmem := chunkMemory.trans entryRAM
  have chunkRegs : chunk.regs={data.regs with
    rcx := data.regs.r9,
    rdx := pending,
    r10 := UInt64.ofBitVec (base+2119808).toBitVec} := by
    rw [chunkRegisters,entryRegs]
  rw [show fuel+7+5*data.regs.r9.toNat=(fuel+4+5*data.regs.r9.toNat)+3 by omega]
  apply put_slice_small_copy_entry_exec execute executor chunk base stop (fuel+4+5*data.regs.r9.toNat) post
    (by simpa only [chunkRAM] using code)
    (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
  intro copying copyMemory copyVectors copyRegisters
  have copyRAM : copying.dmem=data.dmem := copyMemory.trans chunkRAM
  have copyRegs : copying.regs={data.regs with
    rax := 0,
    rcx := data.regs.r9,
    rdx := pending,
    rdi := UInt64.ofBitVec ((base+2119808).toBitVec+pending.toBitVec),
    r10 := UInt64.ofBitVec (base+2119808).toBitVec} := by
    rw [copyRegisters,chunkRegs]
    rfl
  have nonempty : 0<data.regs.r9.toNat := by
    rcases Nat.eq_zero_or_pos data.regs.r9.toNat with zero | nonempty
    · exact False.elim (positive (UInt64.toNat_inj.mp zero))
    · exact nonempty
  apply put_slice_small_loop execute executor owned data.regs.r9.toNat copying base stop
    data.regs.r9.toNat 0 (fuel+4) source post
    (by simpa only [copyRAM] using code) codeOwned
    (by simpa only [copyRegs] using sourceOwned)
    (by simpa only [copyRegs,UInt64.toBitVec_ofBitVec] using disjoint)
    (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
    (by rw [copyRegs]) (by rw [copyRegs]; rfl) nonempty (by omega)
    (by simpa only [copyRAM,copyRegs] using readable)
    (by simpa only [copyRAM,copyRegs,UInt64.toBitVec_ofBitVec] using writable)
    (by intro offset impossible; omega)
  intro copied loopFrame loopVectors loopRegisters loopIndex loopBytes
  have copiedRAM : ∀ address, owned address → copied.dmem.get? address=data.dmem.get? address := by
    intro address member
    rw [loopFrame address member,copyRAM]
  have copiedVectors : copied.zmms=data.zmms :=
    loopVectors.trans (copyVectors.trans (chunkVectors.trans (entryVectors.trans sizeVectors)))
  have copiedRax : copied.regs.rax=data.regs.r9 := UInt64.toNat_inj.mp loopIndex
  have copiedRegs : copied.regs={data.regs with
    rax := data.regs.r9,
    rcx := data.regs.r9,
    rdx := pending,
    rsi := copied.regs.rsi,
    rdi := UInt64.ofBitVec ((base+2119808).toBitVec+pending.toBitVec),
    r10 := UInt64.ofBitVec (base+2119808).toBitVec} := by
    simpa only [copyRegs,copiedRax] using loopRegisters
  have copiedDestination : copied.regs.rdi=UInt64.ofBitVec ((base+2119808).toBitVec+pending.toBitVec) := by
    rw [copiedRegs]
  have copiedLength : copied.regs.rcx=data.regs.r9 := by rw [copiedRegs]
  have copiedPending : copied.regs.rdx=pending := by rw [copiedRegs]
  have copiedRemaining : copied.regs.r9=data.regs.r9 := by rw [copiedRegs]
  have copiedBytes : ∀ index, index<data.regs.r9.toNat → Mem.loadInt copied.dmem
      ((base+2119808).toBitVec+pending.toBitVec+BitVec.ofNat 64 index) 1=some ((source index).toNat : Int) := by
    simpa only [copiedDestination,UInt64.toBitVec_ofBitVec] using loopBytes
  have copiedCode := bytesAt_frame copiedRAM codeOwned code
  have copiedCount : Mem.loadInt copied.dmem (base+2119776).toBitVec 8=some (pending.toNat : Int) := by
    rw [loadInt_frame _ 8 copiedRAM countOwned]
    exact count
  apply put_slice_small_count_complete_exec execute executor copied base stop (pending.toNat : Int) fuel post
    copiedCode (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega) copiedCount
    (by rw [copiedRemaining,copiedLength])
  intro current finalMemory finalVectors finalRegisters
  apply resume copied current copiedRAM copiedVectors copiedRegs copiedBytes
  · simpa only [copiedLength,copiedPending] using finalMemory
  · exact finalVectors.trans copiedVectors
  · simpa only [copiedLength,copiedPending] using finalRegisters

end Mochi.Machine.Mread
