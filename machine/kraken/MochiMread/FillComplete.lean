import MochiMread.FillVectorComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

/-- The common return restores the caller frame after a completed fill. -/
theorem fill_return_owned (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (byte : UInt8)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (outside : ∀ offset : Nat, offset ∈ [194,197] → base+.ofNat offset ≠ stop)
    (frame : ∀ address, owned address → data.dmem.get? address=caller.dmem.get? address)
    (registers : data.regs={caller.regs with rax := data.regs.rax,rcx := data.regs.rcx,rdx := data.regs.rdx,r8 := data.regs.r8})
    (copied : ∀ offset, offset < caller.regs.rdx.toNat → Mem.loadInt data.dmem
      (caller.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int))
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith (stepFillUsing fetchFillScalar) stop (MemcpyReturn owned caller (fun _ => byte)) 2
      ⟨data,base+194⟩ := by
  apply runsWith_post_mono (h := fill_return data base stop code outside returnWord)
  intro final result
  rcases result with ⟨value,memory,vectors,stack,rbx,rbp,r12,r13,r14,r15⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have destination := congrArg Reg64s.rdi registers
    exact value.trans destination
  · simpa [memory] using copied
  · intro address member
    rw [memory]
    exact frame address member
  · have saved := congrArg Reg64s.rsp registers
    simpa only [saved] using stack
  · have saved := congrArg Reg64s.rbx registers
    exact rbx.trans saved
  · have saved := congrArg Reg64s.rbp registers
    exact rbp.trans saved
  · have saved := congrArg Reg64s.r12 registers
    exact r12.trans saved
  · have saved := congrArg Reg64s.r13 registers
    exact r13.trans saved
  · have saved := congrArg Reg64s.r14 registers
    exact r14.trans saved
  · have saved := congrArg Reg64s.r15 registers
    exact r15.trans saved

/-- Scalar-tail execution establishes the full fill and System V return contract. -/
theorem fill_tail_return (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (index : Nat) (byte : UInt8)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ offset, offset < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < caller.regs.rdx.toNat →
      address ≠ data.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈
      [106,109,113,117,120,123,126,128,131,133,137,141,144,146,154,165,176,180,185,189,192,194,197] →
      base+.ofNat offset ≠ stop)
    (frame : ∀ address, owned address → data.dmem.get? address=caller.dmem.get? address)
    (registers : data.regs={caller.regs with rax := data.regs.rax,rcx := data.regs.rcx,rdx := data.regs.rdx,r8 := data.regs.r8})
    (lengthWord : data.regs.rcx.toNat=caller.regs.rdx.toNat) (indexWord : data.regs.rax.toNat=index)
    (inside : index < caller.regs.rdx.toNat) (low : data.regs.rsi.toBitVec.take 8=byte.toBitVec)
    (writable : ∀ offset, offset < caller.regs.rdx.toNat → ∃ old : Int, Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (copied : ∀ offset, offset < index → Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int))
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith (stepFillUsing fetchFillScalar) stop (MemcpyReturn owned caller (fun _ => byte))
      (5*(caller.regs.rdx.toNat-index)+34) ⟨data,base+106⟩ := by
  have fuel : 5*(caller.regs.rdx.toNat-index)+34=2+5*(caller.regs.rdx.toNat-index)+32 := by omega
  rw [fuel]
  refine fill_tail_all owned data base stop caller.regs.rdx.toNat index 2 byte
    (MemcpyReturn owned caller (fun _ => byte)) code codeOwned disjoint ?_ lengthWord indexWord
    inside low writable copied ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · intro final finalFrame finalVectors finalRegisters finalIndex finalCopied
    have combined : final.regs={caller.regs with rax := final.regs.rax,rcx := final.regs.rcx,rdx := final.regs.rdx,r8 := final.regs.r8} := by
      rw [finalRegisters,registers]
    apply fill_return_owned owned caller final base stop byte (bytesAt_frame finalFrame codeOwned code)
      ?_ ?_ combined ?_ ?_
    · intro offset member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
      omega
    · intro address member
      exact (finalFrame address member).trans (frame address member)
    · have destination : final.regs.rdi=caller.regs.rdi := by
        have saved := congrArg Reg64s.rdi combined
        exact saved
      simpa only [destination] using finalCopied
    · have stack : final.regs.rsp=data.regs.rsp := by rw [finalRegisters]
      rw [stack,loadInt_frame data.regs.rsp.toBitVec 8 finalFrame stackOwned]
      exact returnWord

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

/-- Every long count executes the vector blocks and its scalar remainder. -/
theorem fill_long_return (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (byte : UInt8)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ offset, offset < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < caller.regs.rdx.toNat →
      address ≠ data.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 207 → base+.ofNat offset ≠ stop)
    (frame : ∀ address, owned address → data.dmem.get? address=caller.dmem.get? address)
    (registers : data.regs={caller.regs with rax := data.regs.rax,rcx := data.regs.rcx,rdx := data.regs.rdx,r8 := data.regs.r8})
    (lengthWord : data.regs.rcx.toNat=caller.regs.rdx.toNat)
    (long : 32 ≤ caller.regs.rdx.toNat) (low : data.regs.rsi.toBitVec.take 8=byte.toBitVec)
    (writable : ∀ offset, offset < caller.regs.rdx.toNat → ∃ old : Int, Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith (stepFillUsing fetchFillScalar) stop (MemcpyReturn owned caller (fun _ => byte))
      (5*caller.regs.rdx.toNat+80) ⟨data,base+30⟩ := by
  let len := caller.regs.rdx.toNat
  let aligned : UInt64 := (18446744073709551584 : UInt64) &&& data.regs.rcx
  have alignedValue : aligned.toNat=len/32*32 := by
    change (18446744073709551584#64 &&& data.regs.rcx.toBitVec).toNat=_
    rw [BitVec.and_comm,fill_align_value,UInt64.toNat_toBitVec,lengthWord]
  have bound : len < 2^64 := caller.regs.rdx.toBitVec.isLt
  have prefixBound : aligned.toNat ≤ len := by rw [alignedValue]; exact Nat.div_mul_le_self len 32
  have positive : 0 < aligned.toNat := by rw [alignedValue]; dsimp [len]; omega
  have blocks : aligned.toNat%32=0 := by rw [alignedValue]; omega
  apply runsWith_fuel_mono (n := (5*len+72)+8) (by omega)
  refine fill_vector_prefix data base stop byte aligned (5*len+72)
    (MemcpyReturn owned caller (fun _ => byte)) code ?_ low rfl ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  · intro prepared preparedMemory preparedVectors preparedRegisters
    have destination : prepared.regs.rdi=data.regs.rdi := by rw [preparedRegisters]
    have preparedCount : prepared.regs.rcx.toNat=len := by simpa only [preparedRegisters] using lengthWord
    have preparedIndex : prepared.regs.rax.toNat=aligned.toNat := by rw [preparedRegisters]
    have preparedFrame : ∀ address, owned address → prepared.dmem.get? address=caller.dmem.get? address := by
      simpa only [preparedMemory] using frame
    have preparedCombined : prepared.regs={caller.regs with rax := prepared.regs.rax,rcx := prepared.regs.rcx,rdx := prepared.regs.rdx,r8 := prepared.regs.r8} := by
      rw [preparedRegisters,registers]
    let selected := fun address => owned address ∨ ∃ offset, aligned.toNat ≤ offset ∧ offset < len ∧
      address=prepared.regs.rdi.toBitVec+BitVec.ofNat 64 offset
    have selectedCode : ∀ offset, offset < readerMemsetBytes.length →
        selected (base.toBitVec+BitVec.ofNat 64 offset) := by
      intro offset small
      exact Or.inl (codeOwned offset small)
    have selectedDisjoint : ∀ address, selected address → ∀ offset, offset < aligned.toNat →
        address ≠ prepared.regs.rdi.toBitVec+BitVec.ofNat 64 offset := by
      intro address member offset small
      rcases member with member | ⟨tail,lower,upper,atTail⟩
      · simpa only [destination] using disjoint address member offset (by omega)
      · rw [atTail]
        exact offset_address_ne prepared.regs.rdi.toBitVec tail offset (by omega) (by omega) (by omega)
    have prefixWritable : ∀ offset, offset < aligned.toNat → ∃ old : Int, Mem.loadInt prepared.dmem
        (prepared.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old := by
      intro offset small
      simpa only [preparedMemory,destination] using writable offset (by omega)
    apply runsWith_fuel_mono (n := (5*(len-aligned.toNat)+38)+5*aligned.toNat+5) (by omega)
    refine fill_vector_all selected prepared base stop aligned.toNat (5*(len-aligned.toNat)+38) byte
      (MemcpyReturn owned caller (fun _ => byte)) (by simpa only [preparedMemory] using code)
      selectedCode selectedDisjoint ?_ (by omega) positive blocks ?_ ?_ ?_ prefixWritable ?_
    · intro offset member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega
    · rw [preparedRegisters]
    · rw [preparedRegisters]
      change (data.regs.rdi.toBitVec+aligned.toBitVec)=data.regs.rdi.toBitVec+BitVec.ofNat 64 aligned.toNat
      simp
    · rw [preparedVectors]
      exact fill_ymm0_set data (byte.toBitVec.replicate 32)
    · intro filled filledFrame filledVectors filledRegisters filledEndpoint filledBytes
      have destinationFilled : filled.regs.rdi=prepared.regs.rdi := by rw [filledRegisters]
      have copiedPrefix : ∀ offset, offset < aligned.toNat → Mem.loadInt filled.dmem
          (filled.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some (byte.toNat : Int) := filledBytes
      have fullWritable : ∀ offset, offset < len → ∃ old : Int, Mem.loadInt filled.dmem
          (filled.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old := by
        intro offset small
        by_cases headChunk : offset < aligned.toNat
        · exact ⟨byte.toNat,copiedPrefix offset headChunk⟩
        · rw [destinationFilled,loadInt_frame _ 1 filledFrame (by
            intro part partSmall
            have zero : part=0 := by omega
            subst part
            simp only [BitVec.add_zero]
            exact Or.inr ⟨offset,by omega,small,rfl⟩)]
          simpa only [preparedMemory,destination] using writable offset small
      have frameFilled : ∀ address, owned address → filled.dmem.get? address=caller.dmem.get? address := by
        intro address member
        exact (filledFrame address (Or.inl member)).trans (preparedFrame address member)
      have combinedFilled : filled.regs={caller.regs with rax := filled.regs.rax,rcx := filled.regs.rcx,rdx := filled.regs.rdx,r8 := filled.regs.r8} := by
        rw [filledRegisters,preparedCombined]
      have codeFilled : BytesAt filled.dmem base.toBitVec readerMemsetBytes :=
        bytesAt_frame filledFrame selectedCode (by simpa only [preparedMemory] using code)
      have returnFilled : Mem.loadInt filled.dmem filled.regs.rsp.toBitVec 8=some stop.toInt := by
        have stack : filled.regs.rsp=data.regs.rsp := by rw [filledRegisters,preparedRegisters]
        rw [stack,loadInt_frame _ 8 (fun address member => filledFrame address (Or.inl member)) stackOwned,
          preparedMemory]
        exact returnWord
      have countFilled : filled.regs.rcx.toNat=len := by
        have saved := congrArg Reg64s.rcx filledRegisters
        simpa only [saved] using preparedCount
      have indexFilled : filled.regs.rax.toNat=aligned.toNat := by
        have saved := congrArg Reg64s.rax filledRegisters
        simpa only [saved] using preparedIndex
      refine fill_vector_finish filled base stop (5*(len-aligned.toNat)+34)
        (MemcpyReturn owned caller (fun _ => byte)) codeFilled ?_ ?_
      · intro offset member
        apply outside
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      · intro tailData tailMemory tailVectors tailRegisters
        have countTail : tailData.regs.rcx.toNat=len := by simpa only [tailRegisters] using countFilled
        have indexTail : tailData.regs.rax.toNat=aligned.toNat := by simpa only [tailRegisters] using indexFilled
        have destinationTail : tailData.regs.rdi=filled.regs.rdi := by rw [tailRegisters]
        have combinedTail : tailData.regs={caller.regs with rax := tailData.regs.rax,rcx := tailData.regs.rcx,rdx := tailData.regs.rdx,r8 := tailData.regs.r8} := by
          rw [tailRegisters,combinedFilled]
        have frameTail : ∀ address, owned address → tailData.dmem.get? address=caller.dmem.get? address := by
          simpa only [tailMemory] using frameFilled
        have codeTail : BytesAt tailData.dmem base.toBitVec readerMemsetBytes := by
          simpa only [tailMemory] using codeFilled
        have returnTail : Mem.loadInt tailData.dmem tailData.regs.rsp.toBitVec 8=some stop.toInt := by
          simpa only [tailMemory,tailRegisters] using returnFilled
        have same : filled.regs.rcx=filled.regs.rax ↔ len=aligned.toNat := by
          rw [←UInt64.toNat_inj,countFilled,indexFilled]
        simp only [same]
        by_cases done : len=aligned.toNat
        · simp only [done,↓reduceIte]
          apply runsWith_fuel_mono (n := 2) (by omega)
          apply fill_return_owned owned caller tailData base stop byte codeTail
            (by intro offset member; apply outside; simp only [List.mem_cons,List.mem_nil_iff,or_false] at member; omega)
            frameTail combinedTail ?_ returnTail
          have destinationOriginal : filled.regs.rdi=caller.regs.rdi := by
            have saved := congrArg Reg64s.rdi combinedFilled
            exact saved
          intro offset small
          have smallAligned : offset < aligned.toNat := by
            change offset < len at small
            omega
          simpa only [tailMemory,destinationOriginal] using copiedPrefix offset smallAligned
        · simp only [done,↓reduceIte]
          apply fill_tail_return owned caller tailData base stop aligned.toNat byte codeTail codeOwned ?_ ?_
            (by intro offset member; apply outside; simp only [List.mem_cons,List.mem_nil_iff,or_false] at member; omega)
            frameTail combinedTail countTail indexTail (by omega) ?_ ?_ ?_ returnTail
          · have stack : tailData.regs.rsp=data.regs.rsp := by rw [tailRegisters,filledRegisters,preparedRegisters]
            simpa only [stack] using stackOwned
          · have destinationOriginal : tailData.regs.rdi=data.regs.rdi := by
              rw [tailRegisters,filledRegisters,preparedRegisters]
            simpa only [destinationOriginal] using disjoint
          · have source : tailData.regs.rsi=data.regs.rsi := by rw [tailRegisters,filledRegisters,preparedRegisters]
            simpa only [source] using low
          · simpa only [tailMemory,destinationTail] using fullWritable
          · simpa only [tailMemory,destinationTail] using copiedPrefix

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

/-- The actual nonempty entry composes the short and vectorized fill paths. -/
theorem fill_nonempty_runs (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ offset, offset < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < data.regs.rdx.toNat →
      address ≠ data.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 207 → base+.ofNat offset ≠ stop)
    (positive : 0 < data.regs.rdx.toNat)
    (writable : ∀ offset, offset < data.regs.rdx.toNat → ∃ old : Int, Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith (stepFillUsing fetchFillScalar) stop
      (MemcpyReturn owned data (fun _ => data.regs.rsi.toUInt8))
      (5*data.regs.rdx.toNat+100) ⟨data,base⟩ := by
  apply runsWith_fuel_mono (n := (5*data.regs.rdx.toNat+93)+7) (by omega)
  refine fill_nonempty_entry data base stop (5*data.regs.rdx.toNat+93)
    (MemcpyReturn owned data (fun _ => data.regs.rsi.toUInt8)) code ?_ positive ?_ ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  · intro short entered enteredMemory enteredVectors enteredRegisters
    have enteredDestination : entered.regs.rdi=data.regs.rdi := by rw [enteredRegisters]
    have enteredStack : entered.regs.rsp=data.regs.rsp := by rw [enteredRegisters]
    have codeEntered : BytesAt entered.dmem base.toBitVec readerMemsetBytes := by
      simpa only [enteredMemory] using code
    apply runsWith_fuel_mono (n := (5*data.regs.rdx.toNat+91)+2) (by omega)
    refine fill_short_prefix entered base stop (5*data.regs.rdx.toNat+91)
      (MemcpyReturn owned data (fun _ => data.regs.rsi.toUInt8)) codeEntered ?_ ?_
    · intro offset member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega
    · intro tailData tailMemory tailVectors tailRegisters
      have combined : tailData.regs={data.regs with rax := tailData.regs.rax,rcx := tailData.regs.rcx,rdx := tailData.regs.rdx,r8 := tailData.regs.r8} := by
        rw [tailRegisters,enteredRegisters]
      have memory : tailData.dmem=data.dmem := tailMemory.trans enteredMemory
      apply runsWith_fuel_mono (n := 5*(data.regs.rdx.toNat-0)+34) (by omega)
      refine fill_tail_return owned data tailData base stop 0 data.regs.rsi.toUInt8
        (by simpa only [memory] using code) codeOwned ?_ ?_ ?_ ?_ combined ?_ ?_ positive ?_ ?_ ?_ ?_
      · simpa only [tailRegisters,enteredStack] using stackOwned
      · simpa only [tailRegisters,enteredDestination] using disjoint
      · intro offset member
        apply outside
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      · intro address member
        rw [memory]
      · rw [tailRegisters,enteredRegisters]
      · rw [tailRegisters]
        rfl
      · rw [tailRegisters,enteredRegisters]
        rfl
      · simpa only [memory,tailRegisters,enteredDestination] using writable
      · intro offset small
        omega
      · simpa only [memory,tailRegisters,enteredStack] using returnWord
  · intro long entered enteredMemory enteredVectors enteredRegisters
    have enteredDestination : entered.regs.rdi=data.regs.rdi := by rw [enteredRegisters]
    have enteredStack : entered.regs.rsp=data.regs.rsp := by rw [enteredRegisters]
    apply runsWith_fuel_mono (n := 5*data.regs.rdx.toNat+80) (by omega)
    refine fill_long_return owned data entered base stop data.regs.rsi.toUInt8
      (by simpa only [enteredMemory] using code) codeOwned ?_ ?_ outside ?_ ?_ ?_ long ?_ ?_ ?_
    · simpa only [enteredStack] using stackOwned
    · simpa only [enteredDestination] using disjoint
    · intro address member
      rw [enteredMemory]
    · rw [enteredRegisters]
    · rw [enteredRegisters]
    · rw [enteredRegisters]
      rfl
    · simpa only [enteredMemory,enteredDestination] using writable
    · simpa only [enteredMemory,enteredStack] using returnWord

/-- Every machine-word count fills exactly that many bytes and returns its destination. -/
theorem reader_memset_runs (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerMemsetBytes)
    (codeOwned : ∀ offset, offset < readerMemsetBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < data.regs.rdx.toNat →
      address ≠ data.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 207 → base+.ofNat offset ≠ stop)
    (writable : ∀ offset, offset < data.regs.rdx.toNat → ∃ old : Int, Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith (stepFillUsing fetchFillScalar) stop
      (MemcpyReturn owned data (fun _ => data.regs.rsi.toUInt8))
      (5*data.regs.rdx.toNat+100) ⟨data,base⟩ := by
  by_cases empty : data.regs.rdx=0
  · apply runsWith_fuel_mono (n := 6) (by omega)
    refine fill_empty_runs owned data base stop code ?_ empty returnWord
    intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  · apply fill_nonempty_runs owned data base stop code codeOwned stackOwned disjoint outside ?_ writable returnWord
    have nonzero : data.regs.rdx.toNat ≠ 0 := by
      intro zero
      apply empty
      exact UInt64.toNat_inj.mp zero
    omega

end Mochi.Machine.Mread
