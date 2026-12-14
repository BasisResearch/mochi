import MochiMread.FillPrefix

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

/-- A single fill byte changes exactly the selected in-range byte. -/
theorem fill_byte_window_load (mem : DataMem) (destination : BitVec 64) (byte : UInt8)
    (count index offset : Nat) (fits : count < 2^64) (inside : index < count) (small : offset < count) :
    Mem.loadInt (Mem.storeInt mem (destination+BitVec.ofNat 64 index) 1 byte.toBitVec.toInt)
      (destination+BitVec.ofNat 64 offset) 1=
        if offset=index then some (byte.toNat : Int)
        else Mem.loadInt mem (destination+BitVec.ofNat 64 offset) 1 := by
  by_cases equal : offset=index
  · subst offset
    simpa using load_stored_byte mem (destination+BitVec.ofNat 64 index) byte
  · simp only [equal,↓reduceIte]
    exact load_store_byte_other _ _ _ _
      (offset_address_ne destination offset index (by omega) (by omega) equal)

/-- An even, positive scalar suffix executes every remaining pair. -/
theorem fill_tail_even (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (len index fuel : Nat)
    (byte : UInt8) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ offset, offset < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < len →
      address ≠ data.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [176,180,185,189,192] → base+.ofNat offset ≠ stop)
    (lengthWord : data.regs.rcx.toNat=len) (indexWord : data.regs.rax.toNat=index)
    (inside : index < len) (even : (len-index)%2=0)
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
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+5*(len-index)) ⟨data,base+176⟩ := by
  apply runsWith_fuel_mono (n := fuel+5*((len-index)/2)) (by omega)
  apply fill_tail_loop owned ((len-index)/2) data base stop len index fuel byte post code codeOwned
    disjoint outside lengthWord indexWord inside (by omega) low writable copied resume

/-- The actual parity branch, optional byte, NOPs and pair loop fill the suffix. -/
theorem fill_tail_after_first (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (len index fuel : Nat)
    (byte : UInt8) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ offset, offset < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < len →
      address ≠ data.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [128,131,133,137,141,144,146,154,165,176,180,185,189,192] →
      base+.ofNat offset ≠ stop)
    (lengthWord : data.regs.rcx.toNat=len) (indexWord : data.regs.rax.toNat=index)
    (inside : index < len) (parity : data.regs.rdx.toNat%2=(len-index)%2)
    (low : data.regs.rsi.toBitVec.take 8=byte.toBitVec)
    (writable : ∀ offset, offset < len → ∃ old : Int, Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (copied : ∀ offset, offset < index → Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int))
    (resume : ∀ current : MachineData,
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      current.zmms=data.zmms →
      current.regs={data.regs with rax := current.regs.rax,rdx := current.regs.rdx} →
      current.regs.rax.toNat=len →
      (∀ offset, offset < len → Mem.loadInt current.dmem
        (current.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int)) →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel ⟨current,base+194⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+5*(len-index)+10) ⟨data,base+128⟩ := by
  apply runsWith_fuel_mono (n := (fuel+5*(len-index)+8)+2) (by omega)
  refine fill_tail_parity_dispatch data base stop (fuel+5*(len-index)+8) post code
    (by intro offset member; apply outside; simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢; omega) ?_
  intro dispatched memory vectors registers
  have destination : dispatched.regs.rdi=data.regs.rdi := by rw [registers]
  have source : dispatched.regs.rsi=data.regs.rsi := by rw [registers]
  have count : dispatched.regs.rcx.toNat=len := by simpa only [registers] using lengthWord
  have position : dispatched.regs.rax.toNat=index := by simpa only [registers] using indexWord
  have writableNow : ∀ offset, offset < len → ∃ old : Int, Mem.loadInt dispatched.dmem
      (dispatched.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old := by
    simpa only [memory,destination] using writable
  have copiedNow : ∀ offset, offset < index → Mem.loadInt dispatched.dmem
      (dispatched.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int) := by
    simpa only [memory,destination] using copied
  have disjointNow : ∀ address, owned address → ∀ offset, offset < len →
      address ≠ dispatched.regs.rdi.toBitVec+BitVec.ofNat 64 offset := by
    simpa only [destination] using disjoint
  have codeNow : BytesAt dispatched.dmem base.toBitVec readerMemsetBytes := by simpa only [memory] using code
  have lowNow : dispatched.regs.rsi.toBitVec.take 8=byte.toBitVec := by simpa only [source] using low
  by_cases even : data.regs.rdx.toNat%2=0
  · simp only [even,↓reduceIte]
    apply runsWith_fuel_mono (n := fuel+5*(len-index)) (by omega)
    refine fill_tail_even owned dispatched base stop len index fuel byte post codeNow codeOwned
      disjointNow (by intro offset member; apply outside; simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢; omega) count position inside
      (by omega) lowNow writableNow copiedNow ?_
    intro final frame finalVectors finalRegisters finalIndex finalCopied
    apply resume final
    · simpa only [memory] using frame
    · exact finalVectors.trans vectors
    · rw [finalRegisters,registers]
    · exact finalIndex
    · exact finalCopied
  · simp only [even,↓reduceIte]
    obtain ⟨old,slot⟩ := writableNow index inside
    have counter : dispatched.regs.rax.toBitVec=BitVec.ofNat 64 index := by
      rw [←position]; simp
    apply runsWith_fuel_mono (n := (fuel+5*(len-index)+4)+4) (by omega)
    refine fill_tail_extra owned dispatched base stop byte old (fuel+5*(len-index)+4) post codeNow
      codeOwned ?_ (by intro offset member; apply outside; simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢; omega) lowNow ?_ ?_
    · intro address member
      simpa only [counter] using disjointNow address member index inside
    · simpa only [counter] using slot
    · intro extra extraMemory extraVectors extraRegisters extraFrame
      have destinationExtra : extra.regs.rdi=dispatched.regs.rdi := by rw [extraRegisters]
      have positionExtra : extra.regs.rax.toNat=index+1 := by
        rw [extraRegisters,UInt64.toNat_add,position,show (1 : UInt64).toNat=1 by rfl]
        apply Nat.mod_eq_of_lt
        have bound : len < 2^64 := by
          have bound := data.regs.rcx.toBitVec.isLt
          simpa only [UInt64.toNat_toBitVec,lengthWord] using bound
        omega
      have copiedExtra : ∀ offset, offset < index+1 → Mem.loadInt extra.dmem
          (extra.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int) := by
        intro offset small
        rw [extraMemory,destinationExtra,counter]
        rw [fill_byte_window_load _ _ _ len index offset (by
          have bound := data.regs.rcx.toBitVec.isLt
          simpa only [UInt64.toNat_toBitVec,lengthWord] using bound) inside (by omega)]
        split
        · rfl
        · exact copiedNow offset (by omega)
      have writableExtra : ∀ offset, offset < len → ∃ old : Int, Mem.loadInt extra.dmem
          (extra.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old := by
        intro offset small
        rw [extraMemory,destinationExtra,counter]
        rw [fill_byte_window_load _ _ _ len index offset (by
          have bound := data.regs.rcx.toBitVec.isLt
          simpa only [UInt64.toNat_toBitVec,lengthWord] using bound) inside small]
        split
        · exact ⟨byte.toNat,rfl⟩
        · exact writableNow offset small
      have limit : (dispatched.regs.rax+1).toNat=index+1 := by simpa only [extraRegisters] using positionExtra
      simp only [count,limit]
      by_cases done : len ≤ index+1
      · have finished : len=index+1 := by omega
        simp only [done,↓reduceIte]
        apply runsWith_fuel_mono (n := fuel) (by omega)
        apply resume extra
        · intro address member
          simpa only [memory] using extraFrame address member
        · exact extraVectors.trans vectors
        · rw [extraRegisters,registers]
        · omega
        · simpa only [finished] using copiedExtra
      · simp only [done,↓reduceIte]
        apply runsWith_fuel_mono (n := (fuel+5*(len-(index+1)))+3) (by omega)
        refine fill_tail_nops extra base stop (fuel+5*(len-(index+1))) post
          (bytesAt_frame extraFrame codeOwned codeNow)
          (by intro offset member; apply outside; simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢; omega) ?_
        refine fill_tail_even owned extra base stop len (index+1) fuel byte post
          (bytesAt_frame extraFrame codeOwned codeNow) codeOwned ?_
          (by intro offset member; apply outside; simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢; omega) ?_ positionExtra (by omega)
          (by omega) ?_ writableExtra copiedExtra ?_
        · simpa only [destinationExtra] using disjointNow
        · simpa only [extraRegisters] using count
        · simpa only [extraRegisters] using lowNow
        · intro final frame finalVectors finalRegisters finalIndex finalCopied
          apply resume final
          · intro address member
            simpa only [memory] using (frame address member).trans (extraFrame address member)
          · exact (finalVectors.trans extraVectors).trans vectors
          · rw [finalRegisters,extraRegisters,registers]
          · exact finalIndex
          · exact finalCopied

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

/-- The full scalar tail writes every remaining byte and reaches the return block. -/
theorem fill_tail_all (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (len index fuel : Nat)
    (byte : UInt8) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ offset, offset < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < len →
      address ≠ data.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈
      [106,109,113,117,120,123,126,128,131,133,137,141,144,146,154,165,176,180,185,189,192] →
      base+.ofNat offset ≠ stop)
    (lengthWord : data.regs.rcx.toNat=len) (indexWord : data.regs.rax.toNat=index)
    (inside : index < len) (low : data.regs.rsi.toBitVec.take 8=byte.toBitVec)
    (writable : ∀ offset, offset < len → ∃ old : Int, Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (copied : ∀ offset, offset < index → Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int))
    (resume : ∀ current : MachineData,
      (∀ address, owned address → current.dmem.get? address=data.dmem.get? address) →
      current.zmms=data.zmms →
      current.regs={data.regs with rax := current.regs.rax,rdx := current.regs.rdx} →
      current.regs.rax.toNat=len →
      (∀ offset, offset < len → Mem.loadInt current.dmem
        (current.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int)) →
      runsWith (stepFillUsing fetchFillScalar) stop post fuel ⟨current,base+194⟩) :
    runsWith (stepFillUsing fetchFillScalar) stop post (fuel+5*(len-index)+32) ⟨data,base+106⟩ := by
  have bound : len < 2^64 := by
    have bound := data.regs.rcx.toBitVec.isLt
    simpa only [UInt64.toNat_toBitVec,lengthWord] using bound
  have counter : data.regs.rax.toBitVec=BitVec.ofNat 64 index := by
    rw [←indexWord]; simp
  obtain ⟨old,slot⟩ := writable index inside
  let remaining : UInt64 := (~~~data.regs.rax)+data.regs.rcx
  have remainderValue : remaining.toNat=len-index-1 := by
    change (~~~data.regs.rax.toBitVec+data.regs.rcx.toBitVec).toNat=_
    rw [fill_tail_remaining _ _ (by simpa only [UInt64.toNat_toBitVec,lengthWord,indexWord] using inside)]
    simp only [UInt64.toNat_toBitVec,lengthWord,indexWord]
  apply runsWith_fuel_mono (n := (fuel+5*(len-index)+25)+7) (by omega)
  refine fill_tail_first owned data base stop byte remaining old (fuel+5*(len-index)+25) post
    code codeOwned ?_ ?_ low rfl ?_ ?_
  · intro address member
    simpa only [counter] using disjoint address member index inside
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · simpa only [counter] using slot
  · intro first memory vectors registers frame
    have destination : first.regs.rdi=data.regs.rdi := by rw [registers]
    have input : first.regs.rsi=data.regs.rsi := by rw [registers]
    have count : first.regs.rcx.toNat=len := by simpa only [registers] using lengthWord
    have position : first.regs.rax.toNat=index+1 := by
      rw [registers,UInt64.toNat_add,indexWord,show (1 : UInt64).toNat=1 by rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have selectedByte (offset : Nat) (small : offset < len) :
        Mem.loadInt first.dmem (first.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=
          if offset=index then some (byte.toNat : Int)
          else Mem.loadInt data.dmem (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1 := by
      rw [memory,destination,counter]
      exact fill_byte_window_load _ _ _ len index offset bound inside small
    have copiedFirst : ∀ offset, offset < index+1 → Mem.loadInt first.dmem
        (first.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int) := by
      intro offset small
      rw [selectedByte offset (by omega)]
      split
      · rfl
      · exact copied offset (by omega)
    have advanced : (data.regs.rax+1).toNat=index+1 := by simpa only [registers] using position
    simp only [lengthWord,advanced]
    by_cases done : len ≤ index+1
    · have finished : len=index+1 := by omega
      simp only [done,↓reduceIte]
      apply runsWith_fuel_mono (n := fuel) (by omega)
      apply resume first frame vectors
      · rw [registers]
      · omega
      · simpa only [finished] using copiedFirst
    · simp only [done,↓reduceIte]
      apply runsWith_fuel_mono (n := fuel+5*(len-(index+1))+10) (by omega)
      refine fill_tail_after_first owned first base stop len (index+1) fuel byte post
        (bytesAt_frame frame codeOwned code) codeOwned ?_ ?_ count position (by omega) ?_ ?_ ?_
        copiedFirst ?_
      · simpa only [destination] using disjoint
      · intro offset member
        apply outside
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
        omega
      · rw [registers,remainderValue]
        omega
      · simpa only [input] using low
      · intro offset small
        rw [selectedByte offset small]
        split
        · exact ⟨byte.toNat,rfl⟩
        · exact writable offset small
      · intro final finalFrame finalVectors finalRegisters finalIndex finalCopied
        apply resume final
        · intro address member
          exact (finalFrame address member).trans (frame address member)
        · exact finalVectors.trans vectors
        · rw [finalRegisters,registers]
        · exact finalIndex
        · exact finalCopied

end Mochi.Machine.Mread
