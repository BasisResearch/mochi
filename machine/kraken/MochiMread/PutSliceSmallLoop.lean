import MochiMread.PutSliceSmallIteration
import MochiMread.MemcpyLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] runsWith

/-- Induction over the remaining bytes composes the real five-instruction copy loop. -/
theorem put_slice_small_loop (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (remaining : Nat)
    (d : MachineData) (base stop : Int64) (len index fuel : Nat)
    (source : Nat → UInt8) (post : MachineState → Prop)
    (code : BytesAt d.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ offset, offset < readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (sourceOwned : ∀ offset, offset < len → owned (d.regs.r8.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < len →
      address ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [320,325,329,333,336] → base+.ofNat offset ≠ stop)
    (lengthWord : d.regs.rcx.toNat=len) (indexWord : d.regs.rax.toNat=index)
    (inside : index < len) (count : index+remaining=len)
    (readable : ∀ offset, offset < len → Mem.loadInt d.dmem
      (d.regs.r8.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int))
    (writable : ∀ offset, offset < len → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (copied : ∀ offset, offset < index → Mem.loadInt d.dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int))
    (resume : ∀ current : MachineData,
      (∀ address, owned address → current.dmem.get? address=d.dmem.get? address) →
      current.zmms=d.zmms →
      current.regs={d.regs with rax := current.regs.rax,rsi := current.regs.rsi} →
      current.regs.rax.toNat=len →
      (∀ offset, offset < len → Mem.loadInt current.dmem
        (current.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int)) →
      runsWith execute stop post fuel ⟨current,base+338⟩) :
    runsWith execute stop post (fuel+5*remaining) ⟨d,base+320⟩ := by
  induction remaining generalizing d index with
  | zero => omega
  | succ remaining inductionHypothesis =>
    have bound : len < 2^64 := by
      have wordBound : d.regs.rcx.toNat < 2^64 := d.regs.rcx.toBitVec.isLt
      omega
    have counter : d.regs.rax.toBitVec=BitVec.ofNat 64 index := by
      rw [←indexWord]
      simp
    obtain ⟨oldByte,slot⟩ := writable index inside
    simp only [Nat.mul_succ,←Nat.add_assoc]
    refine put_slice_small_iteration execute executor owned d base stop (source index) oldByte (fuel+5*remaining) post
      code codeOwned ?_ outside ?_ ?_ ?_
    · intro address member
      simpa only [counter] using disjoint address member index inside
    · simpa only [counter] using readable index inside
    · simpa only [counter] using slot
    · intro current memory vectors registers frame
      have destination : current.regs.rdi=d.regs.rdi := by rw [registers]
      have input : current.regs.r8=d.regs.r8 := by rw [registers]
      have length : current.regs.rcx=d.regs.rcx := by rw [registers]
      have nextIndex : current.regs.rax.toNat=index+1 := by
        rw [registers,UInt64.toNat_add,indexWord,show (1 : UInt64).toNat=1 by rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have newByte : Mem.loadInt current.dmem
          (current.regs.rdi.toBitVec+BitVec.ofNat 64 index) 1=some ((source index).toNat : Int) := by
        rw [memory,destination,counter]
        exact load_stored_byte d.dmem _ (source index)
      have otherByte : ∀ offset, offset < len → offset ≠ index →
          Mem.loadInt current.dmem (current.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=
            Mem.loadInt d.dmem (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1 := by
        intro offset small different
        rw [memory,destination,counter]
        exact load_store_byte_other d.dmem _ _ _
          (offset_address_ne d.regs.rdi.toBitVec offset index (by omega) (by omega) different)
      have copiedNext : ∀ offset, offset < index+1 → Mem.loadInt current.dmem
          (current.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int) := by
        intro offset small
        by_cases same : offset=index
        · simpa only [same] using newByte
        · rw [otherByte offset (by omega) same]
          exact copied offset (by omega)
      have last : d.regs.rcx.toBitVec=d.regs.rax.toBitVec+1 ↔ len=index+1 := by
        constructor
        · intro words
          have numbers := congrArg BitVec.toNat words
          simpa only [BitVec.toNat_add,UInt64.toNat_toBitVec,lengthWord,indexWord,
            show (1 : BitVec 64).toNat=1 by rfl,Nat.mod_eq_of_lt (show index+1 < 2^64 by omega)] using numbers
        · intro numbers
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add,UInt64.toNat_toBitVec,lengthWord,indexWord,numbers,
            show (1 : BitVec 64).toNat=1 by rfl,Nat.mod_eq_of_lt (show index+1 < 2^64 by omega)]
      simp only [last]
      by_cases finished : len=index+1
      · simp only [finished,↓reduceIte]
        apply runsWith_fuel_mono (n := fuel) (by omega)
        refine resume current frame vectors ?_ (nextIndex.trans finished.symm) ?_
        · rw [registers]
        · simpa only [finished] using copiedNext
      · simp only [finished,↓reduceIte]
        apply inductionHypothesis current (index+1)
        · exact bytesAt_frame frame codeOwned code
        · simpa only [input] using sourceOwned
        · simpa only [destination] using disjoint
        · simpa only [length] using lengthWord
        · exact nextIndex
        · omega
        · omega
        · intro offset small
          rw [input]
          have retained := loadInt_frame (d.regs.r8.toBitVec+BitVec.ofNat 64 offset) 1 frame (by
            intro byteOffset byteSmall
            have zero : byteOffset=0 := by omega
            subst byteOffset
            simpa only [BitVec.add_zero] using sourceOwned offset small)
          rw [retained]
          exact readable offset small
        · intro offset small
          by_cases same : offset=index
          · subst offset
            exact ⟨(source index).toNat,newByte⟩
          · rw [otherByte offset small same]
            exact writable offset small
        · exact copiedNext
        · intro final finalFrame finalVectors finalRegisters finalIndex finalCopied
          apply resume final
          · intro address member
            exact (finalFrame address member).trans (frame address member)
          · exact finalVectors.trans vectors
          · simpa only [registers] using finalRegisters
          · exact finalIndex
          · exact finalCopied

end Mochi.Machine.Mread

