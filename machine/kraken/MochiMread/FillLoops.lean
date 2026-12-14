import MochiMread.FillMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

/-- Every pair of remaining tail bytes executes the real loop before the
common continuation. The source byte and selected caller memory are retained. -/
theorem fill_tail_loop (owned : BitVec 64 → Prop) (remaining : Nat)
    (data : MachineData) (base stop : Int64) (len index fuel : Nat)
    (byte : UInt8) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ offset, offset < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < len →
      address ≠ data.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [176,180,185,189,192] → base+.ofNat offset ≠ stop)
    (lengthWord : data.regs.rcx.toNat=len) (indexWord : data.regs.rax.toNat=index)
    (inside : index < len) (count : index+2*remaining=len)
    (low : data.regs.rsi.toBitVec.take 8=byte.toBitVec)
    (writable : ∀ offset, offset < len → ∃ old : Int, Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (copied : ∀ offset, offset < index → Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int))
    (resume : ∀ current : MachineData,
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      current.zmms=data.zmms → current.regs={data.regs with rax := current.regs.rax} →
      current.regs.rax.toNat=len →
      (∀ offset, offset < len → Mem.loadInt current.dmem
        (current.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int)) →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel ⟨current,base+194⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+5*remaining) ⟨data,base+176⟩ := by
  induction remaining generalizing data index with
  | zero => omega
  | succ remaining induction =>
    have bound : len < 2^64 := by
      have wordBound : data.regs.rcx.toNat < 2^64 := data.regs.rcx.toBitVec.isLt
      omega
    have counter : data.regs.rax.toBitVec=BitVec.ofNat 64 index := by
      rw [←indexWord]
      simp
    have nextAddress : data.regs.rdi.toBitVec+data.regs.rax.toBitVec+1#64=
        data.regs.rdi.toBitVec+BitVec.ofNat 64 (index+1) := by
      rw [counter,BitVec.ofNat_add,BitVec.add_assoc]
    obtain ⟨oldFirst,firstSlot⟩ := writable index inside
    obtain ⟨oldSecond,secondSlot⟩ := writable (index+1) (by omega)
    simp only [Nat.mul_succ,←Nat.add_assoc]
    refine fill_tail_iteration owned data base stop byte oldFirst oldSecond (fuel+5*remaining) post
      code codeOwned ?_ outside low ?_ ?_ ?_
    · intro address member offset small
      have selected := disjoint address member (index+offset) (by omega)
      simpa only [counter,BitVec.ofNat_add,BitVec.add_assoc] using selected
    · simpa only [counter] using firstSlot
    · simpa only [nextAddress] using secondSlot
    · intro current memory vectors registers frame
      have destination : current.regs.rdi=data.regs.rdi := by rw [registers]
      have input : current.regs.rsi=data.regs.rsi := by rw [registers]
      have length : current.regs.rcx=data.regs.rcx := by rw [registers]
      have nextIndex : current.regs.rax.toNat=index+2 := by
        rw [registers,UInt64.toNat_add,indexWord,show (2 : UInt64).toNat=2 by rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have selectedByte (offset : Nat) (small : offset < len) :
          Mem.loadInt current.dmem (current.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=
            if offset=index ∨ offset=index+1 then some (byte.toNat : Int)
            else Mem.loadInt data.dmem (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1 := by
        rw [memory,destination,nextAddress,counter]
        exact fill_pair_load data.dmem data.regs.rdi.toBitVec byte len index offset bound (by omega) small
      have copiedNext : ∀ offset, offset < index+2 → Mem.loadInt current.dmem
          (current.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int) := by
        intro offset small
        rw [selectedByte offset (by omega)]
        split
        · rfl
        · exact copied offset (by omega)
      have comparison : (data.regs.rax.toBitVec+2#64).toNat=index+2 := by
        simp only [BitVec.toNat_add,UInt64.toNat_toBitVec,indexWord,show (2#64).toNat=2 by rfl,
          Nat.mod_eq_of_lt (show index+2 < 2^64 by omega)]
      simp only [comparison,lengthWord]
      by_cases finished : len=index+2
      · simp only [finished,Nat.lt_irrefl,↓reduceIte]
        apply runsWith_fuel_mono (n := fuel) (by omega)
        refine resume current frame vectors ?_ (nextIndex.trans finished.symm) ?_
        · rw [registers]
        · simpa only [finished] using copiedNext
      · have keepGoing : index+2 < len := by omega
        simp only [keepGoing,↓reduceIte]
        apply induction current (index+2)
        · exact bytesAt_frame frame codeOwned code
        · simpa only [destination] using disjoint
        · simpa only [length] using lengthWord
        · exact nextIndex
        · exact keepGoing
        · omega
        · simpa only [input] using low
        · intro offset small
          rw [selectedByte offset small]
          split
          · exact ⟨byte.toNat,rfl⟩
          · exact writable offset small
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

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem fill_vector_loop (owned : BitVec 64 → Prop) (remaining : Nat)
    (data : MachineData) (base stop : Int64) (destination : BitVec 64) (len index fuel : Nat)
    (byte : UInt8) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ offset, offset < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < len →
      address ≠ destination+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [80,84,88,93,96] → base+.ofNat offset ≠ stop)
    (bound : len < 2^64) (counter : data.regs.rdx.toBitVec=destination+BitVec.ofNat 64 index)
    (endpoint : data.regs.r8.toBitVec=destination+BitVec.ofNat 64 len)
    (inside : index < len) (count : index+64*remaining=len)
    (lanes : data.zmms.get (.ymm .mm0)=byte.toBitVec.replicate 32)
    (writable : ∀ offset, offset < len → ∃ old : Int, Mem.loadInt data.dmem
      (destination+BitVec.ofNat 64 offset) 1=some old)
    (copied : ∀ offset, offset < index → Mem.loadInt data.dmem
      (destination+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int))
    (resume : ∀ current : MachineData,
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      current.zmms=data.zmms → current.regs={data.regs with rdx := current.regs.rdx} →
      current.regs.rdx.toBitVec=destination+BitVec.ofNat 64 len →
      (∀ offset, offset < len → Mem.loadInt current.dmem
        (destination+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int)) →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel ⟨current,base+98⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+5*remaining) ⟨data,base+80⟩ := by
  induction remaining generalizing data index with
  | zero => omega
  | succ remaining induction =>
    have addPosition (amount : Nat) :
        (destination+BitVec.ofNat 64 index)+BitVec.ofNat 64 amount=
          destination+BitVec.ofNat 64 (index+amount) := by
      rw [BitVec.ofNat_add,BitVec.add_assoc]
    obtain ⟨oldFirst,firstSlot⟩ := writable_word_of_bytes data.dmem data.regs.rdx.toBitVec 32 (by
      intro offset small
      have selected := writable (index+offset) (by omega)
      simpa only [counter,addPosition] using selected)
    obtain ⟨oldSecond,secondSlot⟩ := writable_word_of_bytes data.dmem (data.regs.rdx.toBitVec+32#64) 32 (by
      intro offset small
      have selected := writable (index+32+offset) (by omega)
      simpa only [counter,BitVec.ofNat_add,BitVec.add_assoc] using selected)
    simp only [Nat.mul_succ,←Nat.add_assoc]
    refine fill_vector_iteration owned data base stop (byte.toBitVec.replicate 32)
      oldFirst oldSecond (fuel+5*remaining) post code codeOwned ?_ outside lanes firstSlot secondSlot ?_
    · intro address member offset small
      simpa only [counter,addPosition] using disjoint address member (index+offset) (by omega)
    · intro current memory vectors registers frame
      have nextCounter : current.regs.rdx.toBitVec=destination+BitVec.ofNat 64 (index+64) := by
        rw [registers]
        change data.regs.rdx.toBitVec+64#64=_
        rw [counter]
        exact addPosition 64
      have selectedByte (offset : Nat) (small : offset < len) :
          Mem.loadInt current.dmem (destination+BitVec.ofNat 64 offset) 1=
            if index ≤ offset ∧ offset < index+64 then some (byte.toNat : Int)
            else Mem.loadInt data.dmem (destination+BitVec.ofNat 64 offset) 1 := by
        rw [memory,counter]
        have result := fill_vector_window_load data.dmem destination byte len index offset bound (by omega) small
        simpa only [BitVec.ofNat_add,BitVec.add_assoc] using result
      have copiedNext : ∀ offset, offset < index+64 → Mem.loadInt current.dmem
          (destination+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int) := by
        intro offset small
        rw [selectedByte offset (by omega)]
        split
        · rfl
        · exact copied offset (by omega)
      have last : data.regs.r8.toBitVec=data.regs.rdx.toBitVec+64#64 ↔ len=index+64 := by
        rw [endpoint,counter]
        change destination+BitVec.ofNat 64 len=
          (destination+BitVec.ofNat 64 index)+BitVec.ofNat 64 64 ↔ _
        rw [addPosition]
        constructor
        · intro equal
          apply Classical.byContradiction
          intro different
          exact (offset_address_ne destination len (index+64) bound (by omega) different) equal
        · intro equal
          rw [equal]
      simp only [last]
      by_cases finished : len=index+64
      · simp only [finished,↓reduceIte]
        apply runsWith_fuel_mono (n := fuel) (by omega)
        refine resume current frame vectors ?_ ?_ ?_
        · rw [registers]
        · simpa only [finished] using nextCounter
        · simpa only [finished] using copiedNext
      · simp only [finished,↓reduceIte]
        apply induction current (index+64)
        · exact bytesAt_frame frame codeOwned code
        · exact nextCounter
        · rw [registers]
          exact endpoint
        · omega
        · omega
        · rw [vectors]
          exact lanes
        · intro offset small
          rw [selectedByte offset small]
          split
          · exact ⟨byte.toNat,rfl⟩
          · exact writable offset small
        · exact copiedNext
        · intro final finalFrame finalVectors finalRegisters finalCounter finalCopied
          apply resume final
          · intro address member
            exact (finalFrame address member).trans (frame address member)
          · exact finalVectors.trans vectors
          · simpa only [registers] using finalRegisters
          · exact finalCounter
          · exact finalCopied

end Mochi.Machine.Mread
