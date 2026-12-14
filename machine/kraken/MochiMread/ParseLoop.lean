import MochiMread.ParseDigit

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returnsWith

/-- The actual successful epilogue writes the complete word and returns one. -/
theorem parser_store_return (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64) (old : Int)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (codeOwned : ∀ offset, offset < readerParseBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.r9.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset ∈ [92,95,100] → base+.ofNat offset ≠ stop)
    (writable : Mem.loadInt data.dmem data.regs.r9.toBitVec 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    returnsWith fetchParserScalar stop
      (U8Result {data with dmem := Mem.storeInt data.dmem data.regs.r9.toBitVec 8 data.regs.rsi.toBitVec.toInt} 1)
      3 ⟨data,base+92⟩ := by
  let written := Mem.storeInt data.dmem data.regs.r9.toBitVec 8 data.regs.rsi.toBitVec.toInt
  have frame : ∀ address, owned address → written.get? address=data.dmem.get? address := by
    intro address member
    apply Mem.get?_storeInt_of_ne
    exact disjoint address member
  have codeAfter := bytesAt_frame frame codeOwned code
  have returnAfter : Mem.loadInt written data.regs.rsp.toBitVec 8=some stop.toInt := by
    rw [loadInt_frame _ 8 frame stackOwned]
    exact returnWord
  refine returnsWith_step (outside 92 (by decide)) (parser_fetch_at_92 base code) ?_
  simp_mmap_at
  simp only [MachineData.store,writable,Effects.All]
  refine returnsWith_step (outside 95 (by decide)) (parser_fetch_at_95 base codeAfter) ?_
  simp_mmap_at
  refine returnsWith_step (outside 100 (by decide)) (parser_fetch_at_100 base codeAfter) ?_
  simp_mmap_at
  dsimp only [written] at returnAfter
  simp [returnAfter,Effects.All,returnsWith,U8Result]

theorem parser_character_prepare (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes) (outside : base+81 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdx := UInt64.ofBitVec (BitVec.setWidth 64
        (BitVec.setWidth 32 (data.regs.rax.toBitVec+18446744073709551568#64)))} →
      returnsWith fetchParserScalar stop post fuel ⟨current,base+84⟩) :
    returnsWith fetchParserScalar stop post (fuel+1) ⟨data,base+81⟩ := by
  refine returnsWith_step outside (parser_fetch_at_81 base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · rfl

theorem parser_character_compare (data : MachineData) (base stop : Int64) (byte : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : base+84 ≠ stop ∧ base+87 ≠ stop)
    (range : (data.regs.rdx.toBitVec.take 8).toNat ≤ 9 ↔ 48 ≤ byte.toNat ∧ byte.toNat ≤ 57)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → returnsWith fetchParserScalar stop post fuel
        ⟨current,base+(if 48 ≤ byte.toNat ∧ byte.toNat ≤ 57 then 32 else 89)⟩) :
    returnsWith fetchParserScalar stop post (fuel+2) ⟨data,base+84⟩ := by
  refine returnsWith_step outside.1 (parser_fetch_at_84 base code) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64]
  refine returnsWith_step outside.2 (parser_fetch_at_87 base code) ?_
  simp_mmap_at
  have condition : (data.regs.rdx.toBitVec.take 8).toNat < 9 ∨
      data.regs.rdx.toBitVec.take 8-9#8=0#8 ↔ 48 ≤ byte.toNat ∧ byte.toNat ≤ 57 := by
    rw [bv_sub_zero_nat,←range]
    change (data.regs.rdx.toBitVec.take 8).toNat < 9 ∨
      (data.regs.rdx.toBitVec.take 8).toNat=9 ↔ (data.regs.rdx.toBitVec.take 8).toNat ≤ 9
    omega
  simp only [condition]
  by_cases digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57
  · simp only [digit]
    have next := resume
    simp only [digit] at next
    exact next _ rfl rfl rfl
  · simp only [digit]
    have next := resume
    simp only [digit] at next
    exact next _ rfl rfl rfl

theorem parser_wrapped_ascii (byte : UInt8) :
    ((BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 byte.toBitVec+18446744073709551568#64))).take 8).toNat ≤ 9 ↔
      48 ≤ byte.toNat ∧ byte.toNat ≤ 57 := by
  have every : ∀ value : UInt8,
      ((BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.setWidth 64 value.toBitVec+18446744073709551568#64))).take 8).toNat ≤ 9 ↔
        48 ≤ value.toNat ∧ value.toNat ≤ 57 := by decide
  exact every byte

theorem parser_character_branch (data : MachineData) (base stop : Int64) (byte : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : ∀ offset : Nat, offset ∈ [81,84,87] → base+.ofNat offset ≠ stop)
    (byteRegister : data.regs.rax=byte.toUInt64)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      (∃ value : UInt64, current.regs={data.regs with rdx := value}) →
      returnsWith fetchParserScalar stop post fuel
        ⟨current,base+(if 48 ≤ byte.toNat ∧ byte.toNat ≤ 57 then 32 else 89)⟩) :
    returnsWith fetchParserScalar stop post (fuel+3) ⟨data,base+81⟩ := by
  refine parser_character_prepare data base stop (fuel+2) post code (outside 81 (by decide)) ?_
  intro prepared memory vectors registers
  refine parser_character_compare prepared base stop byte fuel post (by simpa only [memory] using code)
    ⟨outside 84 (by decide),outside 87 (by decide)⟩ ?_ ?_
  · simp only [registers,byteRegister]
    change ((BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 byte.toBitVec+18446744073709551568#64))).take 8).toNat ≤ 9 ↔ _
    exact parser_wrapped_ascii byte
  · intro final finalMemory finalVectors finalRegisters
    apply resume final
    · exact finalMemory.trans memory
    · exact finalVectors.trans vectors
    · refine ⟨UInt64.ofBitVec (BitVec.setWidth 64
        (BitVec.setWidth 32 (data.regs.rax.toBitVec+18446744073709551568#64))),?_⟩
      rw [finalRegisters,registers]

theorem parser_nonempty_entry (data : MachineData) (base stop : Int64) (byte : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,3,6,8,10,12,22] → base+.ofNat offset ≠ stop)
    (readable : Mem.loadInt data.dmem data.regs.rdi.toBitVec 1=some (byte.toNat : Int))
    (nonempty : byte ≠ 0)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := byte.toUInt64,r9 := data.regs.rsi,rsi := 0,r8 := 14757395258967641293} →
      returnsWith fetchParserScalar stop post fuel ⟨current,base+81⟩) :
    returnsWith fetchParserScalar stop post (fuel+7) ⟨data,base⟩ := by
  have low : byte.toUInt64.toBitVec.take 8=byte.toBitVec := by
    change (byte.toBitVec.setWidth 64).take 8=byte.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro index small
    simp [BitVec.take,small]
    omega
  have bitsNonzero : byte.toBitVec ≠ 0#8 := by
    intro word
    exact nonempty (UInt8.toBitVec_inj.mp word)
  refine returnsWith_step (by simpa using outside 0 (by decide)) (parser_fetch_at_0 base code) ?_
  simp_mmap_at
  simp [readable,Effects.All]
  refine returnsWith_step (outside 3 (by decide)) (parser_fetch_at_3 base code) ?_
  simp_mmap_at
  refine returnsWith_step (outside 6 (by decide)) (parser_fetch_at_6 base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine returnsWith_step (outside 8 (by decide)) (parser_fetch_at_8 base code) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64,low]
  intro auxiliaryFlag'
  refine returnsWith_step (outside 10 (by decide)) (parser_fetch_at_10 base code) ?_
  simp_mmap_at
  simp only [bitsNonzero,↓reduceIte,Effects.All]
  refine returnsWith_step (outside 12 (by decide)) (parser_fetch_at_12 base code) ?_
  simp_mmap_at
  refine returnsWith_step (outside 22 (by decide)) (parser_fetch_at_22 base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · rfl

theorem parser_frame_trans {before middle after : MachineData}
    (first : WordFrame before middle) (second : WordFrame middle after) : WordFrame before after :=
  ⟨second.memory.trans first.memory,second.vectors.trans first.vectors,
    second.stack.trans first.stack,second.rbx.trans first.rbx,second.rbp.trans first.rbp,
    second.r12.trans first.r12,second.r13.trans first.r13,second.r14.trans first.r14,second.r15.trans first.r15⟩

theorem parser_fold_le (bytes : List UInt8) (value : Nat) :
    value ≤ bytes.foldl (fun value byte => value*10+(byte.toNat-48)) value := by
  induction bytes generalizing value with
  | nil => exact Nat.le_refl _
  | cons byte bytes induction =>
    have increases : value ≤ value*10+(byte.toNat-48) := by omega
    exact Nat.le_trans increases (induction _)

theorem parser_low_byte (byte : UInt8) : byte.toUInt64.toBitVec.take 8=byte.toBitVec := by
  change (byte.toBitVec.setWidth 64).take 8=byte.toBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro index small
  simp [BitVec.take,small]
  omega

theorem parser_tail_boundary (bytes : List UInt8)
    (ascii : ∀ byte, byte ∈ bytes → 48 ≤ byte.toNat ∧ byte.toNat ≤ 57) :
    (if bytes.headD 0=0 then (92 : Int64) else 81)=if bytes.isEmpty then 92 else 81 := by
  cases bytes with
  | nil => rfl
  | cons byte bytes =>
    have digit := ascii byte (by simp)
    have nonzero : byte ≠ 0 := by
      intro empty
      have number : byte.toNat=0 := by rw [empty]; rfl
      omega
    simp only [List.headD_cons,List.isEmpty_cons,nonzero,Bool.false_eq_true,↓reduceIte]

/-- Every bounded ASCII digit string reaches its result store through the actual loop. -/
theorem parser_digits_loop (data : MachineData) (base stop : Int64) (bytes : List UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : ∀ offset : Nat, offset < 101 → base+.ofNat offset ≠ stop)
    (readable : ∀ index, index ≤ bytes.length → Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 index) 1=some ((bytes[index]?.getD 0).toNat : Int))
    (ascii : ∀ byte, byte ∈ bytes → 48 ≤ byte.toNat ∧ byte.toNat ≤ 57)
    (constant : data.regs.r8=14757395258967641293)
    (firstByte : data.regs.rax=(bytes.headD 0).toUInt64)
    (bounded : bytes.foldl (fun value byte => value*10+(byte.toNat-48)) data.regs.rsi.toNat < 2^64)
    (resume : ∀ current : MachineData, WordFrame data current → current.regs.r9=data.regs.r9 →
      current.regs.rsi=(bytes.foldl (fun value byte => value*10+(byte.toNat-48)) data.regs.rsi.toNat).toUInt64 →
      returnsWith fetchParserScalar stop post fuel ⟨current,base+92⟩) :
    returnsWith fetchParserScalar stop post (fuel+19*bytes.length)
      ⟨data,base+(if bytes.isEmpty then 92 else 81)⟩ := by
  induction bytes generalizing data fuel with
  | nil =>
    have word : data.regs.rsi=data.regs.rsi.toNat.toUInt64 := by
      apply UInt64.toBitVec_inj.mp
      simp [Nat.toUInt64_eq]
    simpa only [List.foldl_nil,List.isEmpty_nil,List.length_nil,↓reduceIte,Nat.mul_zero,Nat.add_zero] using
      resume data (by constructor <;> rfl) rfl word
  | cons byte bytes induction =>
    have digit := ascii byte (by simp)
    have asciiTail : ∀ next, next ∈ bytes → 48 ≤ next.toNat ∧ next.toNat ≤ 57 := by
      intro next member
      exact ascii next (List.mem_cons_of_mem byte member)
    have stepBound : data.regs.rsi.toNat*10+(byte.toNat-48) < 2^64 :=
      Nat.lt_of_le_of_lt (parser_fold_le bytes _) (by simpa only [List.foldl_cons] using bounded)
    have fits : data.regs.rsi.toNat ≤ (2^64-1-(byte.toNat-48))/10 :=
      (decimal_guard_iff _ _ (by omega)).mpr stepBound
    have nextExact : (data.regs.rsi.toNat*10+(byte.toNat-48)).toUInt64.toNat=
        data.regs.rsi.toNat*10+(byte.toNat-48) := by
      rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt stepBound]
    have headWord : data.regs.rax=byte.toUInt64 := by simpa only [List.headD_cons] using firstByte
    have following : ((byte::bytes)[1]?.getD 0)=bytes.headD 0 := by cases bytes <;> rfl
    let remaining := fuel+19*bytes.length
    apply returnsWith_fuel_mono (n := (remaining+16)+3) (by
      simp only [remaining,List.length_cons]
      omega)
    refine parser_character_branch data base stop byte (remaining+16) post code ?_ headWord ?_
    · intro offset member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega
    · intro checked checkedMemory checkedVectors changed
      obtain ⟨other,checkedRegisters⟩ := changed
      simp only [digit]
      have checkedFrame : WordFrame data checked := by
        constructor
        · exact checkedMemory
        · exact checkedVectors
        all_goals rw [checkedRegisters]
      have byteRegister : checked.regs.get (.low .rax .W8)=byte.toBitVec := by
        rw [Reg64s.get_low_W8,Reg64s.get64,checkedRegisters]
        change data.regs.rax.toBitVec.take 8=byte.toBitVec
        rw [headWord]
        exact parser_low_byte byte
      refine parser_digit_accept checked base stop byte (bytes.headD 0) remaining post
        (by simpa only [checkedMemory] using code) ?_ digit byteRegister
        (by simpa only [checkedRegisters] using constant)
        (by simpa only [checkedRegisters] using fits) ?_ ?_
      · intro offset member
        apply outside
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
        omega
      · have read := readable 1 (by simp)
        simpa only [checkedMemory,checkedRegisters,following,show BitVec.ofNat 64 1=1#64 by rfl] using read
      · intro advanced advancedMemory advancedVectors advancedRegisters
        have advancedFrame : WordFrame checked advanced := by
          constructor
          · exact advancedMemory
          · exact advancedVectors
          all_goals rw [advancedRegisters]
        have initialFrame := parser_frame_trans checkedFrame advancedFrame
        have pointer : advanced.regs.rdi=data.regs.rdi+1 := by rw [advancedRegisters,checkedRegisters]
        have value : advanced.regs.rsi.toNat=data.regs.rsi.toNat*10+(byte.toNat-48) := by
          simp only [advancedRegisters,checkedRegisters,nextExact]
        have destination : advanced.regs.r9=data.regs.r9 := by rw [advancedRegisters,checkedRegisters]
        rw [parser_tail_boundary bytes asciiTail]
        refine induction advanced fuel (by simpa only [initialFrame.memory] using code) ?_
          asciiTail (by simpa only [advancedRegisters,checkedRegisters] using constant)
          (by simp only [advancedRegisters]) ?_ ?_
        · intro index small
          have address : advanced.regs.rdi.toBitVec+BitVec.ofNat 64 index=
              data.regs.rdi.toBitVec+BitVec.ofNat 64 (index+1) := by
            rw [pointer]
            simp only [UInt64.toBitVec_add,show (1 : UInt64).toBitVec=1#64 by rfl,
              BitVec.ofNat_add,BitVec.add_assoc]
            rw [BitVec.add_comm (1#64) (BitVec.ofNat 64 index)]
          rw [initialFrame.memory,address]
          have read := readable (index+1) (by simp only [List.length_cons]; omega)
          simpa only [List.getElem?_cons_succ] using read
        · rw [value]
          simpa only [List.foldl_cons] using bounded
        · intro final finalFrame finalDestination finalValue
          apply resume final (parser_frame_trans initialFrame finalFrame)
          · exact finalDestination.trans destination
          · simpa only [value,List.foldl_cons] using finalValue

/-- A nonempty bounded ASCII number is stored exactly by the entire compiled split helper. -/
theorem reader_parse_digits (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (bytes : List UInt8) (old : Int)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (codeOwned : ∀ offset, offset < readerParseBytes.length → owned (base.toBitVec+BitVec.ofNat 64 offset))
    (stackOwned : ∀ offset, offset < 8 → owned (data.regs.rsp.toBitVec+BitVec.ofNat 64 offset))
    (disjoint : ∀ address, owned address → ∀ offset, offset < 8 →
      address ≠ data.regs.rsi.toBitVec+BitVec.ofNat 64 offset)
    (outside : ∀ offset : Nat, offset < 101 → base+.ofNat offset ≠ stop)
    (readable : ∀ index, index ≤ bytes.length → Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 index) 1=some ((bytes[index]?.getD 0).toNat : Int))
    (nonempty : bytes ≠ [])
    (ascii : ∀ byte, byte ∈ bytes → 48 ≤ byte.toNat ∧ byte.toNat ≤ 57)
    (bounded : bytes.foldl (fun (value : Nat) (byte : UInt8) => value*10+(byte.toNat-48)) 0 < 2^64)
    (writable : Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    returnsWith fetchParserScalar stop
      (U8Result {data with dmem := Mem.storeInt data.dmem data.regs.rsi.toBitVec 8 (bytes.foldl (fun (value : Nat) (byte : UInt8) => value*10+(byte.toNat-48)) 0).toUInt64.toBitVec.toInt} 1)
      (19*bytes.length+10) ⟨data,base⟩ := by
  have firstNonzero : bytes.headD 0 ≠ 0 := by
    cases bytes with
    | nil => exact False.elim (nonempty rfl)
    | cons byte bytes =>
      have digit := ascii byte (by simp)
      intro zero
      have number : byte.toNat=0 := by simpa only [List.headD_cons,show (0 : UInt8).toNat=0 by rfl] using congrArg UInt8.toNat zero
      omega
  have firstIndex : (bytes[0]?.getD 0)=bytes.headD 0 := by cases bytes <;> rfl
  let result := bytes.foldl (fun (value : Nat) (byte : UInt8) => value*10+(byte.toNat-48)) 0
  let post := U8Result {data with dmem := Mem.storeInt data.dmem data.regs.rsi.toBitVec 8 result.toUInt64.toBitVec.toInt} 1
  apply returnsWith_fuel_mono (n := (3+19*bytes.length)+7) (by omega)
  refine parser_nonempty_entry data base stop (bytes.headD 0) (3+19*bytes.length) post code ?_ ?_ firstNonzero ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  · have read := readable 0 (by omega)
    simpa only [firstIndex,show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using read
  · intro prepared memory vectors registers
    have entryFrame : WordFrame data prepared := by
      constructor
      · exact memory
      · exact vectors
      all_goals rw [registers]
    have loop : returnsWith fetchParserScalar stop post (3+19*bytes.length)
        ⟨prepared,base+(if bytes.isEmpty then 92 else 81)⟩ := by
      refine parser_digits_loop prepared base stop bytes 3 post (by simpa only [memory] using code) outside ?_
        ascii (by simp only [registers]) (by simp only [registers]) ?_ ?_
      · simpa only [memory,registers] using readable
      · simpa only [registers,show (0 : UInt64).toNat=0 by rfl] using bounded
      · intro ready loopFrame destination value
        have callerFrame := parser_frame_trans entryFrame loopFrame
        have output : ready.regs.r9=data.regs.rsi := by simpa only [registers] using destination
        have parsed : ready.regs.rsi=result.toUInt64 := by
          simpa only [result,registers,show (0 : UInt64).toNat=0 by rfl] using value
        have savedCode : BytesAt ready.dmem base.toBitVec readerParseBytes := by
          simpa only [callerFrame.memory] using code
        have run := parser_store_return owned ready base stop old savedCode codeOwned
          (by simpa only [callerFrame.stack] using stackOwned)
          (by simpa only [output] using disjoint) (by
            intro offset member
            apply outside
            simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
            omega)
          (by simpa only [callerFrame.memory,output] using writable)
          (by simpa only [callerFrame.memory,callerFrame.stack] using returnWord)
        let before := {data with dmem := Mem.storeInt data.dmem data.regs.rsi.toBitVec 8 result.toUInt64.toBitVec.toInt}
        let after := {ready with dmem := Mem.storeInt ready.dmem ready.regs.r9.toBitVec 8 ready.regs.rsi.toBitVec.toInt}
        have returnedFrame : WordFrame before after := by
          constructor
          · simp only [before,after,callerFrame.memory,output,parsed]
          · exact callerFrame.vectors
          · exact callerFrame.stack
          · exact callerFrame.rbx
          · exact callerFrame.rbp
          · exact callerFrame.r12
          · exact callerFrame.r13
          · exact callerFrame.r14
          · exact callerFrame.r15
        exact returnsWith_post_mono (fun final returned => returnedFrame.result returned) run
    have notEmpty : bytes.isEmpty=false := by
      cases bytes with
      | nil => exact False.elim (nonempty rfl)
      | cons => rfl
    simpa only [notEmpty,Bool.false_eq_true,↓reduceIte] using loop

end Mochi.Machine.Mread
