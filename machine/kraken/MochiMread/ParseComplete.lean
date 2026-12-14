import MochiMread.ParseLoop

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returnsWith

/-- The emitted reciprocal limit rejects every overflowing decimal update. -/
theorem parser_digit_reject (data : MachineData) (base stop : Int64) (byte : UInt8)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : ∀ offset : Nat, offset < 101 → base+.ofNat offset ≠ stop)
    (digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57)
    (byteRegister : data.regs.get (.low .rax .W8)=byte.toBitVec)
    (constant : data.regs.r8=14757395258967641293)
    (overflow : (2^64-1-(byte.toNat-48))/10 < data.regs.rsi.toNat)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    returnsWith fetchParserScalar stop (U8Result data 0) 12 ⟨data,base+32⟩ := by
  have threshold : ((2^64-1-(byte.toNat-48))/10).toUInt64.toNat=(2^64-1-(byte.toNat-48))/10 := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    omega
  refine parser_digit_limit data base stop byte 4 (U8Result data 0) code ?_ digit byteRegister constant ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
    omega
  · intro prepared memory vectors registers
    have frame : WordFrame data prepared := by
      constructor
      · exact memory
      · exact vectors
      all_goals rw [registers]
    apply returnsWith_post_mono (fun final returned => frame.result returned)
    refine parser_limit_reject prepared base stop (by simpa only [memory] using code) ?_ ?_ ?_
    · intro offset member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega
    · simpa only [registers,threshold] using overflow
    · simpa only [memory,registers] using returnWord

/-- A bounded unsigned decimal fold, with the exact two guards used by the C helper. -/
def decimalParse (value : Nat) : List UInt8 → Option Nat
  | [] => some value
  | byte::bytes =>
      if 48 ≤ byte.toNat ∧ byte.toNat ≤ 57 then
        if value ≤ (2^64-1-(byte.toNat-48))/10 then
          decimalParse (value*10+(byte.toNat-48)) bytes
        else none
      else none

theorem parser_nonzero_boundary (bytes : List UInt8)
    (nonzero : ∀ byte, byte ∈ bytes → byte ≠ 0) :
    (if bytes.headD 0=0 then (92 : Nat) else 81)=(if bytes.isEmpty then 92 else 81) := by
  cases bytes with
  | nil => rfl
  | cons byte bytes =>
    have first := nonzero byte (by simp)
    simp only [List.headD_cons,List.isEmpty_cons,first,Bool.false_eq_true,↓reduceIte]

/-- Invalid characters and overflow return zero without writing any RAM. -/
theorem parser_failure_loop (data : MachineData) (base stop : Int64) (bytes : List UInt8)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : ∀ offset : Nat, offset < 101 → base+.ofNat offset ≠ stop)
    (readable : ∀ index, index ≤ bytes.length → Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 index) 1=some ((bytes[index]?.getD 0).toNat : Int))
    (nonzero : ∀ byte, byte ∈ bytes → byte ≠ 0)
    (constant : data.regs.r8=14757395258967641293)
    (firstByte : data.regs.rax=(bytes.headD 0).toUInt64)
    (failure : decimalParse data.regs.rsi.toNat bytes=none)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    returnsWith fetchParserScalar stop (U8Result data 0) (19*bytes.length+2)
      ⟨data,base+(if bytes.isEmpty then 92 else 81)⟩ := by
  induction bytes generalizing data with
  | nil => simp only [decimalParse,Option.some_ne_none] at failure
  | cons byte bytes induction =>
    have headWord : data.regs.rax=byte.toUInt64 := by simpa only [List.headD_cons] using firstByte
    have following : ((byte::bytes)[1]?.getD 0)=bytes.headD 0 := by cases bytes <;> rfl
    have nonzeroTail : ∀ next, next ∈ bytes → next ≠ 0 := by
      intro next member
      exact nonzero next (List.mem_cons_of_mem byte member)
    apply returnsWith_fuel_mono (n := (19*bytes.length+18)+3) (by simp only [List.length_cons]; omega)
    refine parser_character_branch data base stop byte (19*bytes.length+18) (U8Result data 0) code ?_ headWord ?_
    · intro offset member
      apply outside
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      omega
    · intro checked checkedMemory checkedVectors changed
      obtain ⟨other,checkedRegisters⟩ := changed
      have checkedFrame : WordFrame data checked := by
        constructor
        · exact checkedMemory
        · exact checkedVectors
        all_goals rw [checkedRegisters]
      have checkedCode : BytesAt checked.dmem base.toBitVec readerParseBytes := by
        simpa only [checkedMemory] using code
      have checkedReturn : Mem.loadInt checked.dmem checked.regs.rsp.toBitVec 8=some stop.toInt := by
        simpa only [checkedMemory,checkedRegisters] using returnWord
      by_cases digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57
      · simp only [digit]
        have byteRegister : checked.regs.get (.low .rax .W8)=byte.toBitVec := by
          rw [Reg64s.get_low_W8,Reg64s.get64,checkedRegisters]
          change data.regs.rax.toBitVec.take 8=byte.toBitVec
          rw [headWord]
          exact parser_low_byte byte
        by_cases fits : data.regs.rsi.toNat ≤ (2^64-1-(byte.toNat-48))/10
        · have stepBound := decimal_next_bound data.regs.rsi.toNat (byte.toNat-48) (by omega) fits
          have nextExact : (data.regs.rsi.toNat*10+(byte.toNat-48)).toUInt64.toNat=
              data.regs.rsi.toNat*10+(byte.toNat-48) := by
            rw [Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt stepBound]
          apply returnsWith_post_mono (fun final returned => checkedFrame.result returned)
          refine parser_digit_accept checked base stop byte (bytes.headD 0) (19*bytes.length+2)
            (U8Result checked 0) checkedCode ?_ digit byteRegister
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
            have boundary : (if bytes.headD 0=0 then (92 : Int64) else 81)=
                (if bytes.isEmpty then 92 else 81) := by
              simpa only [apply_ite,show Int64.ofNat 92=(92 : Int64) by decide,show Int64.ofNat 81=(81 : Int64) by decide] using congrArg Int64.ofNat (parser_nonzero_boundary bytes nonzeroTail)
            rw [boundary]
            apply returnsWith_post_mono (fun final returned => advancedFrame.result returned)
            refine induction advanced (by simpa only [initialFrame.memory] using code) ?_ nonzeroTail
              (by simpa only [advancedRegisters,checkedRegisters] using constant)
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
              simpa [decimalParse,digit,fits] using failure
            · simpa only [initialFrame.memory,initialFrame.stack] using returnWord
        · apply returnsWith_fuel_mono (n := 12) (by omega)
          apply returnsWith_post_mono (fun final returned => checkedFrame.result returned)
          exact parser_digit_reject checked base stop byte checkedCode outside digit byteRegister
            (by simpa only [checkedRegisters] using constant)
            (by simpa only [checkedRegisters] using Nat.lt_of_not_ge fits) checkedReturn
      · simp only [digit,↓reduceIte]
        apply returnsWith_fuel_mono (n := 2) (by omega)
        exact parser_zero_frame_returns data checked checkedFrame base stop checkedCode
          ⟨outside 89 (by decide),outside 91 (by decide)⟩ checkedReturn

/-- A successful guarded fold contains only ASCII digits and its natural value fits. -/
theorem decimalParse_some (bytes : List UInt8) (value result : Nat) (bounded : value < 2^64)
    (parsed : decimalParse value bytes=some result) :
    (∀ byte, byte ∈ bytes → 48 ≤ byte.toNat ∧ byte.toNat ≤ 57) ∧
      result=bytes.foldl (fun value byte => value*10+(byte.toNat-48)) value ∧ result < 2^64 := by
  induction bytes generalizing value with
  | nil =>
    have exactValue : value=result := by simpa only [decimalParse,Option.some.injEq] using parsed
    subst result
    exact ⟨by simp,rfl,bounded⟩
  | cons byte bytes induction =>
    by_cases digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57
    · by_cases fits : value ≤ (2^64-1-(byte.toNat-48))/10
      · have nextBound := decimal_next_bound value (byte.toNat-48) (by omega) fits
        have nextParsed : decimalParse (value*10+(byte.toNat-48)) bytes=some result := by
          simpa [decimalParse,digit,fits] using parsed
        obtain ⟨tailDigits,number,limit⟩ := induction _ nextBound nextParsed
        refine ⟨?_,?_,limit⟩
        · intro next member
          rcases List.mem_cons.mp member with same | later
          · simpa only [same] using digit
          · exact tailDigits next later
        · simpa only [List.foldl_cons] using number
      · simp [decimalParse,digit,fits] at parsed
    · simp [decimalParse,digit] at parsed

/-- The split helper rejects every invalid nonempty C string, preserving all RAM. -/
theorem reader_parse_failure (data : MachineData) (base stop : Int64) (bytes : List UInt8)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : ∀ offset : Nat, offset < 101 → base+.ofNat offset ≠ stop)
    (readable : ∀ index, index ≤ bytes.length → Mem.loadInt data.dmem
      (data.regs.rdi.toBitVec+BitVec.ofNat 64 index) 1=some ((bytes[index]?.getD 0).toNat : Int))
    (nonempty : bytes ≠ [])
    (nonzero : ∀ byte, byte ∈ bytes → byte ≠ 0)
    (failure : decimalParse 0 bytes=none)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    returnsWith fetchParserScalar stop (U8Result data 0) (19*bytes.length+9) ⟨data,base⟩ := by
  have firstNonzero : bytes.headD 0 ≠ 0 := by
    cases bytes with
    | nil => exact False.elim (nonempty rfl)
    | cons byte bytes => exact nonzero byte (by simp)
  have firstIndex : (bytes[0]?.getD 0)=bytes.headD 0 := by cases bytes <;> rfl
  apply returnsWith_fuel_mono (n := (19*bytes.length+2)+7) (by omega)
  refine parser_nonempty_entry data base stop (bytes.headD 0) (19*bytes.length+2)
    (U8Result data 0) code ?_ ?_ firstNonzero ?_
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
    have loop := parser_failure_loop prepared base stop bytes (by simpa only [memory] using code)
      outside (by simpa only [memory,registers] using readable) nonzero (by simp only [registers])
      (by simp only [registers])
      (by simpa only [registers,show (0 : UInt64).toNat=0 by rfl] using failure)
      (by simpa only [memory,registers] using returnWord)
    have notEmpty : bytes.isEmpty=false := by
      cases bytes with
      | nil => exact False.elim (nonempty rfl)
      | cons => rfl
    apply returnsWith_post_mono (fun final returned => entryFrame.result returned)
    simpa only [notEmpty,Bool.false_eq_true,↓reduceIte] using loop

/-- Exact output memory, return code and caller-frame contract of a decimal parse. -/
def DecimalResult (data : MachineData) (result : Option Nat) : MachineState → Prop :=
  match result with
  | none => U8Result data 0
  | some value => U8Result
      {data with dmem := Mem.storeInt data.dmem data.regs.rsi.toBitVec 8 value.toUInt64.toBitVec.toInt} 1

/-- Every nonempty C string completes with the exact guarded decimal parse result. -/
theorem reader_parse_complete (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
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
    (nonzero : ∀ byte, byte ∈ bytes → byte ≠ 0)
    (writable : Mem.loadInt data.dmem data.regs.rsi.toBitVec 8=some old)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    returnsWith fetchParserScalar stop (DecimalResult data (decimalParse 0 bytes))
      (19*bytes.length+10) ⟨data,base⟩ := by
  cases parsed : decimalParse 0 bytes with
  | none =>
    simp only [DecimalResult]
    exact returnsWith_fuel_mono (by omega)
      (reader_parse_failure data base stop bytes code outside readable nonempty nonzero parsed returnWord)
  | some value =>
    obtain ⟨ascii,number,bounded⟩ := decimalParse_some bytes 0 value (by decide) parsed
    simp only [DecimalResult,number]
    exact reader_parse_digits owned data base stop bytes old code codeOwned stackOwned disjoint
      outside readable nonempty ascii (by simpa only [number] using bounded) writable returnWord

end Mochi.Machine.Mread
