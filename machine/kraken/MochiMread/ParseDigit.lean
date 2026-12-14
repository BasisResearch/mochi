import MochiMread.ParseArithmetic
import MochiMread.ParseFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returnsWith

/-- The actual unsigned MUL retains its full low and high word result. -/
theorem parser_multiply_continue (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : base+50 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := UInt64.ofBitVec (data.regs.rax.toBitVec*data.regs.r8.toBitVec),
        rdx := UInt64.ofBitVec (BitVec.ofInt 64 ((data.regs.rax.toBitVec.unsigned*data.regs.r8.toBitVec.unsigned) >>> 64))} →
      returnsWith fetchParserScalar stop post fuel ⟨current,base+53⟩) :
    returnsWith fetchParserScalar stop post (fuel+1) ⟨data,base+50⟩ := by
  refine returnsWith_step outside (parser_fetch_multiply base code) ?_
  simp only [instruction,Instr.interp,Operation.interp,RegOrMem.interp,
    MachineData.setReg,Reg64s.get_low_W64,Reg64s.get64,Reg64s.set_low_W64,Reg64s.set64,Effects.All,
    show (Width.W64 == Width.W8)=false by rfl,Bool.false_eq_true,↓reduceIte,
    show Width.W64.bits=64 by rfl,Int64.add_assoc]
  intro signFlag zeroFlag auxiliaryFlag parityFlag
  apply resume
  · rfl
  · rfl
  · rfl

theorem parser_multiply_shift (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : base+50 ≠ stop ∧ base+53 ≠ stop)
    (constant : data.regs.r8=14757395258967641293)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := UInt64.ofBitVec (data.regs.rax.toBitVec*14757395258967641293#64),
        rdx := (data.regs.rax.toNat/10).toUInt64} →
      returnsWith fetchParserScalar stop post fuel ⟨current,base+57⟩) :
    returnsWith fetchParserScalar stop post (fuel+2) ⟨data,base+50⟩ := by
  have quotient : UInt64.ofBitVec
      ((BitVec.ofInt 64 ((data.regs.rax.toBitVec.unsigned*(14757395258967641293#64).unsigned) >>> 64)) >>> 3)=
      (data.regs.rax.toNat/10).toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    rw [decimal_machine_high_shift]
    simp only [UInt64.toNat_toBitVec,Nat.toUInt64_eq,UInt64.toNat_ofNat']
    have bounded := data.regs.rax.toBitVec.isLt
    simp only [UInt64.toNat_toBitVec] at bounded
    omega
  refine parser_multiply_continue data base stop (fuel+1) post code outside.1 ?_
  intro multiplied memory vectors registers
  have codeAfter : BytesAt multiplied.dmem base.toBitVec readerParseBytes := by simpa only [memory] using code
  refine returnsWith_step outside.2 (parser_fetch_quotient_shift base codeAfter) ?_
  simp_mmap_at
  intro auxiliaryFlag overflowFlag
  apply resume
  · exact memory
  · exact vectors
  · simp only [registers,constant,
      show (14757395258967641293 : UInt64).toBitVec=14757395258967641293#64 by rfl,
      show ((3#64).take 8).toNat &&& 63=3 by decide,quotient]

/-- The six emitted digit-conversion instructions prepare the guarded decimal update. -/
theorem parser_digit_prepare (data : MachineData) (base stop : Int64) (byte : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : ∀ offset : Nat, offset ∈ [32,35,38,41,44,47] → base+.ofNat offset ≠ stop)
    (digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57)
    (byteRegister : data.regs.get (.low .rax .W8)=byte.toBitVec)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rcx := (byte.toNat-48).toUInt64,
        rdx := UInt64.ofBitVec (~~~BitVec.ofNat 64 (byte.toNat-48)),
        rax := UInt64.ofBitVec (~~~BitVec.ofNat 64 (byte.toNat-48))} →
      returnsWith fetchParserScalar stop post fuel ⟨current,base+50⟩) :
    returnsWith fetchParserScalar stop post (fuel+6) ⟨data,base+32⟩ := by
  refine returnsWith_step (outside 32 (by decide)) (parser_fetch_at_32 base code) ?_
  simp_mmap_at
  simp only [byteRegister]
  refine returnsWith_step (outside 35 (by decide)) (parser_fetch_at_35 base code) ?_
  simp_mmap_at
  refine returnsWith_step (outside 38 (by decide)) (parser_fetch_at_38 base code) ?_
  simp_mmap_at
  simp only [parser_ascii_digit_signed byte digit]
  refine returnsWith_step (outside 41 (by decide)) (parser_fetch_at_41 base code) ?_
  simp_mmap_at
  refine returnsWith_step (outside 44 (by decide)) (parser_fetch_at_44 base code) ?_
  simp_mmap_at
  refine returnsWith_step (outside 47 (by decide)) (parser_fetch_at_47 base code) ?_
  simp_mmap_at
  apply resume
  · rfl
  · rfl
  · rfl


/-- The actual conversion, complement, multiply and shift produce the overflow limit. -/
theorem parser_digit_limit (data : MachineData) (base stop : Int64) (byte : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : ∀ offset : Nat, offset ∈ [32,35,38,41,44,47,50,53] → base+.ofNat offset ≠ stop)
    (digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57)
    (byteRegister : data.regs.get (.low .rax .W8)=byte.toBitVec)
    (constant : data.regs.r8=14757395258967641293)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rcx := (byte.toNat-48).toUInt64,
        rdx := ((2^64-1-(byte.toNat-48))/10).toUInt64,
        rax := UInt64.ofBitVec ((~~~BitVec.ofNat 64 (byte.toNat-48))*14757395258967641293#64)} →
      returnsWith fetchParserScalar stop post fuel ⟨current,base+57⟩) :
    returnsWith fetchParserScalar stop post (fuel+8) ⟨data,base+32⟩ := by
  apply returnsWith_fuel_mono (n := (fuel+2)+6) (by omega)
  refine parser_digit_prepare data base stop byte (fuel+2) post code ?_ digit byteRegister ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · intro prepared memory vectors registers
    have initial : prepared.regs.rax=UInt64.ofBitVec (~~~BitVec.ofNat 64 (byte.toNat-48)) := by rw [registers]
    have number : prepared.regs.rax.toNat=2^64-1-(byte.toNat-48) := by
      rw [initial,UInt64.toNat_ofBitVec,parser_digit_complement byte digit]
    refine parser_multiply_shift prepared base stop fuel post (by simpa only [memory] using code)
      ⟨outside 50 (by decide),outside 53 (by decide)⟩ (by simpa only [registers] using constant) ?_
    intro final finalMemory finalVectors finalRegisters
    apply resume final
    · exact finalMemory.trans memory
    · exact finalVectors.trans vectors
    · rw [finalRegisters]
      simp only [number]
      simp only [registers]


/-- The actual parser failure epilogue returns zero and retains the caller frame. -/
theorem parser_zero_returns (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : base+89 ≠ stop ∧ base+91 ≠ stop)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    returnsWith fetchParserScalar stop (U8Result data 0) 2 ⟨data,base+89⟩ := by
  refine returnsWith_step outside.1 (parser_fetch_at_89 base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine returnsWith_step outside.2 (parser_fetch_at_91 base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,returnsWith,U8Result]

theorem parser_zero_frame_returns (before current : MachineData) (frame : WordFrame before current)
    (base stop : Int64)
    (code : BytesAt current.dmem base.toBitVec readerParseBytes)
    (outside : base+89 ≠ stop ∧ base+91 ≠ stop)
    (returnWord : Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=some stop.toInt) :
    returnsWith fetchParserScalar stop (U8Result before 0) 2 ⟨current,base+89⟩ := by
  exact returnsWith_post_mono (fun final returned => frame.result returned)
    (parser_zero_returns current base stop code outside returnWord)

/-- A value above the computed overflow limit follows the actual failure branch. -/
theorem parser_limit_reject (data : MachineData) (base stop : Int64)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : ∀ offset : Nat, offset ∈ [57,60,89,91] → base+.ofNat offset ≠ stop)
    (overflow : data.regs.rdx.toNat < data.regs.rsi.toNat)
    (returnWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some stop.toInt) :
    returnsWith fetchParserScalar stop (U8Result data 0) 4 ⟨data,base+57⟩ := by
  refine returnsWith_step (outside 57 (by decide)) (parser_fetch_at_57 base code) ?_
  simp_mmap_at
  refine returnsWith_step (outside 60 (by decide)) (parser_fetch_at_60 base code) ?_
  simp_mmap_at
  simp only [overflow,↓reduceIte,Effects.All]
  apply parser_zero_frame_returns data
  · constructor <;> rfl
  · exact code
  · exact ⟨outside 89 (by decide),outside 91 (by decide)⟩
  · exact returnWord


theorem parser_times_five_address (registers : Reg64s) (position : Std.Rco Int64) :
    (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩
      {base := some (.reg .rsi),idx := some ⟨.rsi,.W32⟩,disp := .int64 0} registers position)=
      registers.rsi.toBitVec+registers.rsi.toBitVec*4#64 := by
  simp [AddrExpr.interp,ConstExpr.interp,BitVec.toAddressSize,BitVec.signed,
    BitVec.take,BitVec.ofInt_add,BitVec.ofInt_mul]

theorem parser_digit_sum_address (registers : Reg64s) (position : Std.Rco Int64) :
    (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩
      {base := some (.reg .rcx),idx := some ⟨.rax,.W16⟩,disp := .int64 0} registers position)=
      registers.rcx.toBitVec+registers.rax.toBitVec*2#64 := by
  simp [AddrExpr.interp,ConstExpr.interp,BitVec.toAddressSize,BitVec.signed,
    BitVec.take,BitVec.ofInt_add,BitVec.ofInt_mul]

theorem parser_decimal_word (value digit : UInt64) (digitBound : digit.toNat < 10)
    (guard : value.toNat ≤ (2^64-1-digit.toNat)/10) :
    (digit.toBitVec+(value.toBitVec+value.toBitVec*4#64)*2#64).toNat=
      value.toNat*10+digit.toNat := by
  have nextBound := decimal_next_bound value.toNat digit.toNat digitBound guard
  simp only [BitVec.toNat_add,BitVec.toNat_mul,UInt64.toNat_toBitVec,
    show (4#64).toNat=4 by rfl,show (2#64).toNat=2 by rfl]
  omega

/-- The six emitted update and byte-test instructions expose the next loop boundary. -/
theorem parser_next_byte (data : MachineData) (base stop : Int64) (byte : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : ∀ offset : Nat, offset ∈ [62,66,70,74,77,79] → base+.ofNat offset ≠ stop)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+1#64) 1=some (byte.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rax := byte.toUInt64,
        rdi := data.regs.rdi+1,
        rsi := UInt64.ofBitVec (data.regs.rcx.toBitVec+(data.regs.rsi.toBitVec+data.regs.rsi.toBitVec*4#64)*2#64)} →
      returnsWith fetchParserScalar stop post fuel ⟨current,base+(if byte=0 then 92 else 81)⟩) :
    returnsWith fetchParserScalar stop post (fuel+6) ⟨data,base+62⟩ := by
  have digitValue : data.regs.rcx+(data.regs.rsi+data.regs.rsi*4)*2=
      UInt64.ofBitVec (data.regs.rcx.toBitVec+(data.regs.rsi.toBitVec+data.regs.rsi.toBitVec*4#64)*2#64) := by
    apply UInt64.toBitVec_inj.mp
    simp
  have read : Mem.loadInt data.dmem (1#64+data.regs.rdi.toBitVec) 1=some (byte.toNat : Int) := by
    simpa only [BitVec.add_comm] using readable
  have low : byte.toUInt64.toBitVec.take 8=byte.toBitVec := by
    change (byte.toBitVec.setWidth 64).take 8=byte.toBitVec
    apply BitVec.eq_of_getLsbD_eq
    intro index small
    simp [BitVec.take,small]
    omega
  refine returnsWith_step (outside 62 (by decide)) (parser_fetch_at_62 base code) ?_
  simp_mmap_at
  simp only [parser_times_five_address]
  refine returnsWith_step (outside 66 (by decide)) (parser_fetch_at_66 base code) ?_
  simp_mmap_at
  refine returnsWith_step (outside 70 (by decide)) (parser_fetch_at_70 base code) ?_
  simp_mmap_at
  simp only [parser_digit_sum_address]
  refine returnsWith_step (outside 74 (by decide)) (parser_fetch_at_74 base code) ?_
  simp_mmap_at
  simp [read,Effects.All]
  refine returnsWith_step (outside 77 (by decide)) (parser_fetch_at_77 base code) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64,low]
  intro auxiliaryFlag
  refine returnsWith_step (outside 79 (by decide)) (parser_fetch_at_79 base code) ?_
  simp_mmap_at
  have zero : byte.toBitVec=0#8 ↔ byte=0 := by
    constructor
    · intro word; exact UInt8.toBitVec_inj.mp word
    · intro word; subst byte; rfl
  simp only [zero]
  by_cases last : byte=0
  · simp only [last,↓reduceIte,Effects.All]
    have next := resume
    simp only [last,↓reduceIte] at next
    apply next
    · rfl
    · rfl
    · rw [UInt64.add_comm 1 data.regs.rdi]
      simp only [digitValue]
  · simp only [last,↓reduceIte,Effects.All]
    have next := resume
    simp only [last,↓reduceIte] at next
    apply next
    · rfl
    · rfl
    · rw [UInt64.add_comm 1 data.regs.rdi]
      simp only [digitValue]


theorem parser_limit_continue (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : base+57 ≠ stop ∧ base+60 ≠ stop)
    (fits : data.regs.rsi.toNat ≤ data.regs.rdx.toNat)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → returnsWith fetchParserScalar stop post fuel ⟨current,base+62⟩) :
    returnsWith fetchParserScalar stop post (fuel+2) ⟨data,base+57⟩ := by
  refine returnsWith_step outside.1 (parser_fetch_at_57 base code) ?_
  simp_mmap_at
  refine returnsWith_step outside.2 (parser_fetch_at_60 base code) ?_
  simp_mmap_at
  have safe : ¬data.regs.rdx.toNat < data.regs.rsi.toNat := by omega
  simp only [safe,↓reduceIte,Effects.All]
  apply resume
  · rfl
  · rfl
  · rfl

/-- Every accepted digit executes the complete sixteen-instruction update path. -/
theorem parser_digit_accept (data : MachineData) (base stop : Int64) (byte following : UInt8)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerParseBytes)
    (outside : ∀ offset : Nat, offset ∈ [32,35,38,41,44,47,50,53,57,60,62,66,70,74,77,79] →
      base+.ofNat offset ≠ stop)
    (digit : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57)
    (byteRegister : data.regs.get (.low .rax .W8)=byte.toBitVec)
    (constant : data.regs.r8=14757395258967641293)
    (fits : data.regs.rsi.toNat ≤ (2^64-1-(byte.toNat-48))/10)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+1#64) 1=some (following.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with
        rcx := (byte.toNat-48).toUInt64,
        rdx := ((2^64-1-(byte.toNat-48))/10).toUInt64,
        rax := following.toUInt64,
        rsi := (data.regs.rsi.toNat*10+(byte.toNat-48)).toUInt64,
        rdi := data.regs.rdi+1} →
      returnsWith fetchParserScalar stop post fuel ⟨current,base+(if following=0 then 92 else 81)⟩) :
    returnsWith fetchParserScalar stop post (fuel+16) ⟨data,base+32⟩ := by
  have digitExact : (byte.toNat-48).toUInt64.toNat=byte.toNat-48 := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    omega
  have thresholdExact : ((2^64-1-(byte.toNat-48))/10).toUInt64.toNat=(2^64-1-(byte.toNat-48))/10 := by
    rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    omega
  have nextBound := decimal_next_bound data.regs.rsi.toNat (byte.toNat-48) (by omega) fits
  have updated : UInt64.ofBitVec
      ((byte.toNat-48).toUInt64.toBitVec+(data.regs.rsi.toBitVec+data.regs.rsi.toBitVec*4#64)*2#64)=
        (data.regs.rsi.toNat*10+(byte.toNat-48)).toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp only [UInt64.toNat_toBitVec]
    rw [parser_decimal_word data.regs.rsi (byte.toNat-48).toUInt64 (by omega) (by simpa only [digitExact] using fits)]
    rw [digitExact,Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt nextBound]
  apply returnsWith_fuel_mono (n := ((fuel+6)+2)+8) (by omega)
  refine parser_digit_limit data base stop byte ((fuel+6)+2) post code ?_ digit byteRegister constant ?_
  · intro offset member
    apply outside
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
    omega
  · intro prepared memory vectors registers
    refine parser_limit_continue prepared base stop (fuel+6) post (by simpa only [memory] using code)
      ⟨outside 57 (by decide),outside 60 (by decide)⟩ ?_ ?_
    · simpa only [registers,thresholdExact] using fits
    · intro compared comparedMemory comparedVectors comparedRegisters
      have codeAfter : BytesAt compared.dmem base.toBitVec readerParseBytes := by
        simpa only [comparedMemory,memory] using code
      refine parser_next_byte compared base stop following fuel post codeAfter ?_ ?_ ?_
      · intro offset member
        apply outside
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at member ⊢
        omega
      · simpa only [comparedMemory,memory,comparedRegisters,registers] using readable
      · intro final finalMemory finalVectors finalRegisters
        apply resume final
        · exact finalMemory.trans (comparedMemory.trans memory)
        · exact finalVectors.trans (comparedVectors.trans vectors)
        · simp only [finalRegisters,comparedRegisters,registers,updated]

end Mochi.Machine.Mread
