import MochiMread.PutSliceFlushCount

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] runsWith

/-- The actual copy-entry instructions and every byte-loop iteration retain their full frame before any count store. -/
theorem put_slice_copy_bytes_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64)
    (source : Nat → UInt8) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (sourceOwned : ∀ index, index<data.regs.rcx.toNat → owned (data.regs.r8.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index<data.regs.rcx.toNat →
      address≠(base+2119808).toBitVec+data.regs.rdx.toBitVec+BitVec.ofNat 64 index)
    (outside : ∀ offset : Nat,
      offset∈[304,306,310,320,325,329,333,336] → base+Int64.ofNat offset≠stop)
    (buffer : data.regs.r10=UInt64.ofBitVec (base+2119808).toBitVec)
    (positive : 0<data.regs.rcx.toNat)
    (readable : ∀ index, index<data.regs.rcx.toNat →
      Mem.loadInt data.dmem (data.regs.r8.toBitVec+BitVec.ofNat 64 index) 1=some ((source index).toNat : Int))
    (writable : ∀ index, index<data.regs.rcx.toNat → ∃ previous : Int,
      Mem.loadInt data.dmem ((base+2119808).toBitVec+data.regs.rdx.toBitVec+BitVec.ofNat 64 index) 1=some previous)
    (resume : ∀ copied : MachineData,
      (∀ address, owned address → copied.dmem.get? address=data.dmem.get? address) →
      copied.zmms=data.zmms →
      copied.regs={data.regs with
        rax := data.regs.rcx,
        rsi := copied.regs.rsi,
        rdi := UInt64.ofBitVec ((base+2119808).toBitVec+data.regs.rdx.toBitVec)} →
      (∀ index, index<data.regs.rcx.toNat → Mem.loadInt copied.dmem
        ((base+2119808).toBitVec+data.regs.rdx.toBitVec+BitVec.ofNat 64 index) 1=some ((source index).toNat : Int)) →
      runsWith execute stop post fuel ⟨copied,base+338⟩) :
    runsWith execute stop post (fuel+3+5*data.regs.rcx.toNat) ⟨data,base+304⟩ := by
  rw [show fuel+3+5*data.regs.rcx.toNat=(fuel+5*data.regs.rcx.toNat)+3 by omega]
  apply put_slice_small_copy_entry_exec execute executor data base stop
    (fuel+5*data.regs.rcx.toNat) post code (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
  intro copying copyMemory copyVectors copyRegisters
  have copyRegs : copying.regs={data.regs with
      rax := 0,
      rdi := UInt64.ofBitVec ((base+2119808).toBitVec+data.regs.rdx.toBitVec)} := by
    rw [copyRegisters,buffer]
    rfl
  apply put_slice_small_loop execute executor owned data.regs.rcx.toNat copying base stop
    data.regs.rcx.toNat 0 fuel source post
    (by simpa only [copyMemory] using code) codeOwned
    (by simpa only [copyRegs] using sourceOwned)
    (by simpa only [copyRegs,UInt64.toBitVec_ofBitVec] using disjoint)
    (by
      intro offset member
      apply outside offset
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega)
    (by rw [copyRegs]) (by rw [copyRegs]; rfl) positive (by omega)
    (by simpa only [copyMemory,copyRegs] using readable)
    (by simpa only [copyMemory,copyRegs,UInt64.toBitVec_ofBitVec] using writable)
    (by intro offset impossible; omega)
  intro copied loopFrame loopVectors loopRegisters loopIndex loopBytes
  have copiedRAM : ∀ address, owned address → copied.dmem.get? address=data.dmem.get? address := by
    intro address member
    rw [loopFrame address member,copyMemory]
  have copiedVectors : copied.zmms=data.zmms := loopVectors.trans copyVectors
  have copiedRax : copied.regs.rax=data.regs.rcx := UInt64.toNat_inj.mp loopIndex
  have copiedRegs : copied.regs={data.regs with
      rax := data.regs.rcx,
      rsi := copied.regs.rsi,
      rdi := UInt64.ofBitVec ((base+2119808).toBitVec+data.regs.rdx.toBitVec)} := by
    simpa only [copyRegs,copiedRax] using loopRegisters
  have copiedDestination : copied.regs.rdi=UInt64.ofBitVec
      ((base+2119808).toBitVec+data.regs.rdx.toBitVec) := by rw [copiedRegs]
  have copiedBytes : ∀ index, index<data.regs.rcx.toNat → Mem.loadInt copied.dmem
      ((base+2119808).toBitVec+data.regs.rdx.toBitVec+BitVec.ofNat 64 index) 1=some ((source index).toNat : Int) := by
    simpa only [copiedDestination,UInt64.toBitVec_ofBitVec] using loopBytes
  exact resume copied copiedRAM copiedVectors copiedRegs copiedBytes

end Mochi.Machine.Mread
