import MochiMread.ReaderWord

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
attribute [local irreducible] returns returnsWith runsWith stepFillUsing

theorem reader_memcpy_scalar_fetch_0 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+.ofNat 0)=some ⟨4,.endbr64⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem reader_memcpy_scalar_fetch_4 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+.ofNat 4)=some ⟨3,regular .W64 (.test (reg .rdx .W64) (operand .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 4 (by decide) (by rfl)

theorem reader_memcpy_scalar_fetch_9 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+.ofNat 9)=some ⟨2,regular .W32 (.xor (reg .rax .W32) (operand .rax .W32))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 9 (by decide) (by rfl)

theorem reader_memcpy_scalar_fetch_11 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+.ofNat 11)=some ⟨5,regular .W32 (.nop 5)⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 11 (by decide) (by rfl)

theorem reader_memcpy_scalar_fetch_16 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+.ofNat 16)=some ⟨4,regular .W32 (.movzx (w' := .W8) (reg .rcx .W32) (.mem (indexed .rsi .rax 0)))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 16 (by decide) (by rfl)

theorem reader_memcpy_scalar_fetch_20 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+.ofNat 20)=some ⟨3,regular .W8 (.mov (.mem (indexed .rdi .rax 0)) (operand .rcx .W8))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 20 (by decide) (by rfl)

theorem reader_memcpy_scalar_fetch_23 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+.ofNat 23)=some ⟨4,regular .W64 (.add (reg .rax .W64) (immediate 1))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 23 (by decide) (by rfl)

theorem reader_memcpy_scalar_fetch_27 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+.ofNat 27)=some ⟨3,regular .W64 (.cmp (reg .rdx .W64) (operand .rax .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 27 (by decide) (by rfl)

theorem reader_memcpy_scalar_fetch_32 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+.ofNat 32)=some ⟨3,regular .W64 (.mov (reg .rax .W64) (operand .rdi .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 32 (by decide) (by rfl)

theorem reader_memcpy_scalar_fetch_35 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+.ofNat 35)=some ⟨1,regular .W64 .ret⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 35 (by decide) (by rfl)

theorem reader_memcpy_scalar_fetch_7 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+7)=some ⟨2,.branch (some .z) (base+32)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 7 (by decide)
  change some (⟨2,Kind.branch (some .z) ((base+7)+2+Int64.ofInt (23))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memcpy_scalar_fetch_30 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemcpyBytes) :
    fetchFillScalar mem (base+30)=some ⟨2,.branch (some .nz) (base+16)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 30 (by decide)
  change some (⟨2,Kind.branch (some .nz) ((base+30)+2+Int64.ofInt (-16))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memcpy_empty_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (source : Nat → UInt8)
    (d : MachineData) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec readerMemcpyBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,32,35] → base+.ofNat offset ≠ stop)
    (empty : d.regs.rdx=0)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (MemcpyReturn owned d source) 5 ⟨d,base⟩ := by
  refine runsWith_reader_scalar_step executor (by simpa using outside 0 (by decide))
    (by simpa using reader_memcpy_scalar_fetch_0 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 4 (by decide)) (reader_memcpy_scalar_fetch_4 base code) ?_
  simp_mmap_at
  simp only [empty]
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 7 (by decide)) (reader_memcpy_scalar_fetch_7 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 32 (by decide)) (reader_memcpy_scalar_fetch_32 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 35 (by decide)) (reader_memcpy_scalar_fetch_35 base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,runsWith]
  refine ⟨rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro index member
    simp only [empty,show (0 : UInt64).toNat=0 by rfl] at member
    omega
  · intro address member
    rfl

theorem reader_memcpy_iteration_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (d : MachineData) (base stop : Int64)
    (byte : UInt8) (oldByte : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt d.dmem base.toBitVec readerMemcpyBytes)
    (codeOwned : ∀ index, index < readerMemcpyBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → address ≠ d.regs.rdi.toBitVec+d.regs.rax.toBitVec)
    (outside : ∀ offset : Nat, offset ∈ [16,20,23,27,30] → base+.ofNat offset ≠ stop)
    (readable : Mem.loadInt d.dmem (d.regs.rsi.toBitVec+d.regs.rax.toBitVec) 1=some (byte.toNat : Int))
    (writable : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+d.regs.rax.toBitVec) 1=some oldByte)
    (resume : ∀ current : MachineData,
      current.dmem=Mem.storeInt d.dmem (d.regs.rdi.toBitVec+d.regs.rax.toBitVec) 1 byte.toBitVec.toInt →
      current.zmms=d.zmms →
      current.regs={d.regs with rax := d.regs.rax+1,rcx := byte.toUInt64} →
      (∀ address, owned address → current.dmem.get? address=d.dmem.get? address) →
      runsWith execute stop post fuel ⟨current,base+(if d.regs.rdx.toBitVec=d.regs.rax.toBitVec+1 then 32 else 16)⟩) :
    runsWith execute stop post (fuel+5) ⟨d,base+16⟩ := by
  have frame : ∀ address, owned address →
      (Mem.storeInt d.dmem (d.regs.rdi.toBitVec+d.regs.rax.toBitVec) 1 byte.toBitVec.toInt).get? address=
        d.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    intro index small
    have zero : index=0 := by omega
    subst index
    simpa only [BitVec.add_zero] using disjoint address member
  have codeAfter := bytesAt_frame frame codeOwned code
  refine runsWith_reader_scalar_step executor (outside 16 (by decide)) (reader_memcpy_scalar_fetch_16 base code) ?_
  simp_mmap_at
  simp [readable,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 20 (by decide)) (reader_memcpy_scalar_fetch_20 base code) ?_
  simp_mmap_at
  have low : byte.toUInt64.toBitVec.take 8=byte.toBitVec := by
    change (byte.toBitVec.setWidth 64).take 8=byte.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro index small
    simp [BitVec.take,small]
    omega
  simp only [Reg64s.get_low_W8,Reg64s.get64,low]
  simp [MachineData.store,writable,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 23 (by decide)) (reader_memcpy_scalar_fetch_23 base codeAfter) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 27 (by decide)) (reader_memcpy_scalar_fetch_27 base codeAfter) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 30 (by decide)) (reader_memcpy_scalar_fetch_30 base codeAfter) ?_
  simp_mmap_at
  have equal : d.regs.rdx.toBitVec-(1#64+d.regs.rax.toBitVec)=0#64 ↔
      d.regs.rdx.toBitVec=d.regs.rax.toBitVec+1 := by
    rw [bv_sub_zero_nat]
    constructor
    · intro number
      exact (BitVec.eq_of_toNat_eq number).trans (BitVec.add_comm _ _)
    · intro word
      exact congrArg BitVec.toNat (word.trans (BitVec.add_comm _ _))
  simp only [equal]
  by_cases last : d.regs.rdx.toBitVec=d.regs.rax.toBitVec+1
  · simp only [last,↓reduceIte,Effects.All,show (30+2 : Int64)=32 by rfl]
    rw [show (32 : Int64)=(if d.regs.rdx.toBitVec=d.regs.rax.toBitVec+1 then 32 else 16)
      from (ite_eq_left last).symm]
    apply resume
    · rfl
    · rfl
    · change {d.regs with rax := 1+d.regs.rax,rcx := byte.toUInt64}=_
      rw [UInt64.add_comm 1 d.regs.rax]
    · exact frame
  · simp only [last,↓reduceIte,Effects.All]
    rw [show (16 : Int64)=(if d.regs.rdx.toBitVec=d.regs.rax.toBitVec+1 then 32 else 16)
      from (ite_eq_right last).symm]
    apply resume
    · rfl
    · rfl
    · change {d.regs with rax := 1+d.regs.rax,rcx := byte.toUInt64}=_
      rw [UInt64.add_comm 1 d.regs.rax]
    · exact frame

theorem reader_memcpy_loop_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (remaining : Nat)
    (d : MachineData) (base stop : Int64) (len index fuel : Nat)
    (source : Nat → UInt8) (post : MachineState → Prop)
    (code : BytesAt d.dmem base.toBitVec readerMemcpyBytes)
    (codeOwned : ∀ offset, offset < readerMemcpyBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (sourceOwned : ∀ offset, offset < len → owned (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < len →
      address ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [16,20,23,27,30] → base+.ofNat offset ≠ stop)
    (lengthWord : d.regs.rdx.toNat=len) (indexWord : d.regs.rax.toNat=index)
    (inside : index < len) (count : index+remaining=len)
    (readable : ∀ offset, offset < len → Mem.loadInt d.dmem
      (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int))
    (writable : ∀ offset, offset < len → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (copied : ∀ offset, offset < index → Mem.loadInt d.dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int))
    (resume : ∀ current : MachineData,
      (∀ address, owned address → current.dmem.get? address=d.dmem.get? address) →
      current.zmms=d.zmms →
      current.regs={d.regs with rax := current.regs.rax,rcx := current.regs.rcx} →
      current.regs.rax.toNat=len →
      (∀ offset, offset < len → Mem.loadInt current.dmem
        (current.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int)) →
      runsWith execute stop post fuel ⟨current,base+32⟩) :
    runsWith execute stop post (fuel+5*remaining) ⟨d,base+16⟩ := by
  induction remaining generalizing d index with
  | zero => omega
  | succ remaining inductionHypothesis =>
    have bound : len < 2^64 := by
      have wordBound : d.regs.rdx.toNat < 2^64 := d.regs.rdx.toBitVec.isLt
      omega
    have counter : d.regs.rax.toBitVec=BitVec.ofNat 64 index := by
      rw [←indexWord]
      simp
    obtain ⟨oldByte,slot⟩ := writable index inside
    simp only [Nat.mul_succ,←Nat.add_assoc]
    refine reader_memcpy_iteration_exec execute executor owned d base stop (source index) oldByte (fuel+5*remaining) post
      code codeOwned ?_ outside ?_ ?_ ?_
    · intro address member
      simpa only [counter] using disjoint address member index inside
    · simpa only [counter] using readable index inside
    · simpa only [counter] using slot
    · intro current memory vectors registers frame
      have destination : current.regs.rdi=d.regs.rdi := by rw [registers]
      have input : current.regs.rsi=d.regs.rsi := by rw [registers]
      have length : current.regs.rdx=d.regs.rdx := by rw [registers]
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
      have last : d.regs.rdx.toBitVec=d.regs.rax.toBitVec+1 ↔ len=index+1 := by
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
          have retained := loadInt_frame (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset) 1 frame (by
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

theorem reader_memcpy_nonempty_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop) (source : Nat → UInt8)
    (d : MachineData) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec readerMemcpyBytes)
    (codeOwned : ∀ offset, offset < readerMemcpyBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (sourceOwned : ∀ offset, offset < d.regs.rdx.toNat → owned (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < d.regs.rdx.toNat →
      address ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,9,11,16,20,23,27,30,32,35] → base+.ofNat offset ≠ stop)
    (nonempty : d.regs.rdx ≠ 0)
    (readable : ∀ offset, offset < d.regs.rdx.toNat → Mem.loadInt d.dmem
      (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int))
    (writable : ∀ offset, offset < d.regs.rdx.toNat → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (MemcpyReturn owned d source) (5*d.regs.rdx.toNat+7) ⟨d,base⟩ := by
  have nonzero : d.regs.rdx.toBitVec ≠ 0#64 := by
    intro word
    exact nonempty (UInt64.toBitVec_inj.mp word)
  have positive : 0 < d.regs.rdx.toNat := by
    apply Nat.pos_of_ne_zero
    intro number
    apply nonzero
    exact BitVec.eq_of_toNat_eq number
  rw [show 5*d.regs.rdx.toNat+7=(2+5*d.regs.rdx.toNat)+5 by omega]
  refine runsWith_reader_scalar_step executor (by simpa using outside 0 (by decide))
    (by simpa using reader_memcpy_scalar_fetch_0 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 4 (by decide)) (reader_memcpy_scalar_fetch_4 base code) ?_
  simp_mmap_at
  intro testFlag
  refine runsWith_reader_scalar_step executor (outside 7 (by decide)) (reader_memcpy_scalar_fetch_7 base code) ?_
  simp_mmap_at
  simp only [nonzero,↓reduceIte,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 9 (by decide)) (reader_memcpy_scalar_fetch_9 base code) ?_
  simp_mmap_at
  intro zeroFlag
  refine runsWith_reader_scalar_step executor (outside 11 (by decide)) (reader_memcpy_scalar_fetch_11 base code) ?_
  simp_mmap_at
  apply reader_memcpy_loop_exec execute executor owned d.regs.rdx.toNat
    (len := d.regs.rdx.toNat) (index := 0) (fuel := 2) (source := source)
  · exact code
  · exact codeOwned
  · exact sourceOwned
  · exact disjoint
  · intro offset member
    apply outside offset
    simp at member ⊢
    omega
  · rfl
  · rfl
  · exact positive
  · omega
  · exact readable
  · exact writable
  · intro offset member
    omega
  · intro current frame vectors registers index copied
    have output : current.regs.rdi=d.regs.rdi := by rw [registers]
    have stack : current.regs.rsp=d.regs.rsp := by rw [registers]
    have afterCode := bytesAt_frame frame codeOwned code
    have afterReturn : Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=some stop.toInt := by
      rw [stack,loadInt_frame d.regs.rsp.toBitVec 8 frame stackOwned]
      exact returnWord
    refine runsWith_reader_scalar_step executor (outside 32 (by decide)) (reader_memcpy_scalar_fetch_32 base afterCode) ?_
    simp_mmap_at
    refine runsWith_reader_scalar_step executor (outside 35 (by decide)) (reader_memcpy_scalar_fetch_35 base afterCode) ?_
    simp_mmap_at
    simp [afterReturn,Effects.All,runsWith]
    refine ⟨output,?_,frame,?_,?_,?_,?_,?_,?_,?_⟩
    · intro offset small
      change Mem.loadInt current.dmem (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=
        some ((source offset).toNat : Int)
      simpa only [output] using copied offset small
    · change (current.regs.rsp+8).toBitVec=d.regs.rsp.toBitVec+8
      rw [stack]
      rfl
    · have preserved := congrArg Reg64s.rbx registers
      exact preserved
    · have preserved := congrArg Reg64s.rbp registers
      exact preserved
    · have preserved := congrArg Reg64s.r12 registers
      exact preserved
    · have preserved := congrArg Reg64s.r13 registers
      exact preserved
    · have preserved := congrArg Reg64s.r14 registers
      exact preserved
    · have preserved := congrArg Reg64s.r15 registers
      exact preserved

theorem reader_memcpy_runs_exec (execute : MachineState → Effects) (executor : ReaderScalarExecutor execute)
    (owned : BitVec 64 → Prop) (source : Nat → UInt8) (d : MachineData) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec readerMemcpyBytes)
    (codeOwned : ∀ offset, offset < readerMemcpyBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (sourceOwned : ∀ offset, offset < d.regs.rdx.toNat → owned (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < d.regs.rdx.toNat →
      address ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [0,4,7,9,11,16,20,23,27,30,32,35] → base+.ofNat offset ≠ stop)
    (readable : ∀ offset, offset < d.regs.rdx.toNat → Mem.loadInt d.dmem
      (d.regs.rsi.toBitVec+BitVec.ofNat 64 offset) 1=some ((source offset).toNat : Int))
    (writable : ∀ offset, offset < d.regs.rdx.toNat → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 offset) 1=some old)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    runsWith execute stop (MemcpyReturn owned d source) (5*d.regs.rdx.toNat+7) ⟨d,base⟩ := by
  by_cases empty : d.regs.rdx=0
  · apply runsWith_fuel_mono (n := 5) (by omega)
    refine reader_memcpy_empty_exec execute executor owned source d base stop code ?_ empty returnWord
    intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · exact reader_memcpy_nonempty_exec execute executor owned source d base stop code codeOwned sourceOwned stackOwned
      disjoint outside empty readable writable returnWord

end Mochi.Machine.Mread
