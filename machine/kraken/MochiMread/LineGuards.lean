import MochiMread.LineGlobals

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The existing line read succeeds exactly with its ordered interval. -/
theorem reader_line_valid_spec (tables : Mochi.Disk.R2.Read.T) (index : Nat) (output : ByteArray)
    (ordered : (if index == 0 then 0 else Mochi.Disk.R2.Read.cell tables.chg (5*(index-1))) ≤
      Mochi.Disk.R2.Read.cell tables.chg (5*index)) :
    (Mochi.Disk.R2.Read.lineOf tables index).run output=
      (Except.ok ((if index == 0 then 0 else Mochi.Disk.R2.Read.cell tables.chg (5*(index-1))),
        Mochi.Disk.R2.Read.cell tables.chg (5*index)),output) := by
  have guard : ¬Mochi.Disk.R2.Read.cell tables.chg (5*index) <
      (if index == 0 then 0 else Mochi.Disk.R2.Read.cell tables.chg (5*(index-1))) := by omega
  simp only [beq_iff_eq] at guard
  simp [Mochi.Disk.R2.Read.lineOf,guard]
  rfl

/-- The existing line read rejects a reversed interval before emitting output. -/
theorem reader_line_damaged_spec (tables : Mochi.Disk.R2.Read.T) (index : Nat) (output : ByteArray)
    (reversed : Mochi.Disk.R2.Read.cell tables.chg (5*index) <
      (if index == 0 then 0 else Mochi.Disk.R2.Read.cell tables.chg (5*(index-1)))) :
    (Mochi.Disk.R2.Read.lineOf tables index).run output=
      (Except.error (4,Mochi.Disk.R2.Read.damagedMsg),output) := by
  simp only [beq_iff_eq] at reversed
  simp [Mochi.Disk.R2.Read.lineOf,Mochi.Disk.R2.Read.damaged,reversed]
  rfl

/-- The zero-index path prepares cell zero's byte offset. -/
theorem reader_line_zero_offset_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes) (outside : base+18 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := 16} →
      runsWith execute stop post fuel ⟨current,base+23⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+18⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_18 base code) ?_
  simp_mmap_at
  apply resume <;> rfl

/-- A rejected end-word read produces the actual zero word before its output store. -/
theorem reader_line_end_zero_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes) (outside : base+108 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := 0} →
      runsWith execute stop post fuel ⟨current,base+110⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+108⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_108 base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  apply resume <;> rfl

/-- The long start-word path passes the guarded byte offset to the word helper. -/
theorem reader_line_word_offset_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes) (outside : base+158 ≠ stop)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := data.regs.rdi} →
      runsWith execute stop post fuel ⟨current,base+161⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+158⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_158 base code) ?_
  simp_mmap_at
  apply resume <;> rfl

/-- The emitted unconditional branch resumes the next line-read block. -/
theorem reader_line_jump_57_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes) (outside : base+57 ≠ stop)
    (resume : runsWith execute stop post fuel ⟨data,base+110⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+57⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_57 base code) ?_
  simp_mmap_at
  exact resume

/-- The emitted unconditional branch resumes the next line-read block. -/
theorem reader_line_jump_173_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes) (outside : base+173 ≠ stop)
    (resume : runsWith execute stop post fuel ⟨data,base+86⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+173⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_173 base code) ?_
  simp_mmap_at
  exact resume

/-- The emitted unconditional branch resumes the next line-read block. -/
theorem reader_line_jump_184_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes) (outside : base+184 ≠ stop)
    (resume : runsWith execute stop post fuel ⟨data,base+23⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+184⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_184 base code) ?_
  simp_mmap_at
  exact resume

theorem reader_line_end_index_address (registers : Reg64s) (position : Std.Rco Int64) :
    (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩
      {base := some (.reg .rcx),idx := some ⟨.rcx,.W32⟩,disp := .int64 0} registers position)=
      registers.rcx.toBitVec+registers.rcx.toBitVec*4#64 := by
  simp [AddrExpr.interp,ConstExpr.interp,BitVec.toAddressSize,BitVec.signed,
    BitVec.take,BitVec.ofInt_add,BitVec.ofInt_mul]

theorem reader_line_start_index_address (registers : Reg64s) (position : Std.Rco Int64) :
    (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩
      {base := some (.reg .rdi),idx := some ⟨.rdi,.W32⟩,disp := .int64 (-5)} registers position)=
      registers.rdi.toBitVec+registers.rdi.toBitVec*4#64+18446744073709551611#64 := by
  simp [AddrExpr.interp,ConstExpr.interp,BitVec.toAddressSize,BitVec.signed,
    BitVec.take,BitVec.ofInt_add,BitVec.ofInt_mul]

/-- The end-row multiplication and actual overflow check retain the wrapped machine index. -/
theorem reader_line_end_index_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (index : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : ∀ offset : Nat, offset ∈ [89,93,103,106] → base+.ofNat offset ≠ stop)
    (computed : index=UInt64.ofBitVec (data.regs.rcx.toBitVec+data.regs.rcx.toBitVec*4#64))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rax := index,rcx := 2305843009213693949} →
      runsWith execute stop post fuel
        ⟨current,base+(if 2305843009213693949 < index.toNat then 108 else 176)⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+89⟩ := by
  refine runsWith_reader_scalar_step executor (outside 89 (by decide)) (reader_line_fetch_89 base code) ?_
  simp_mmap_at
  simp only [reader_line_end_index_address]
  rw [←computed]
  refine runsWith_reader_scalar_step executor (outside 93 (by decide)) (reader_line_fetch_93 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 103 (by decide)) (reader_line_fetch_103 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 106 (by decide)) (reader_line_fetch_106 base code) ?_
  simp_mmap_at
  have order : index.toNat ≤ 2305843009213693949 ↔ ¬2305843009213693949 < index.toNat := by omega
  by_cases overflow : 2305843009213693949 < index.toNat
  all_goals
    simp only [order,overflow,not_true_eq_false,not_false_eq_true,↓reduceIte,Effects.All]
    have next := resume
    simp only [overflow,↓reduceIte] at next
    apply next <;> rfl

/-- The start-row multiplication, zero default and actual overflow check execute as emitted. -/
theorem reader_line_start_index_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (index : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : ∀ offset : Nat, offset ∈ [64,69,71,81,84] → base+.ofNat offset ≠ stop)
    (computed : index=UInt64.ofBitVec
      (data.regs.rdi.toBitVec+data.regs.rdi.toBitVec*4#64+18446744073709551611#64))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdi := index,rax := 0,rsi := 2305843009213693949} →
      runsWith execute stop post fuel
        ⟨current,base+(if 2305843009213693949 < index.toNat then 86 else 128)⟩) :
    runsWith execute stop post (fuel+5) ⟨data,base+64⟩ := by
  refine runsWith_reader_scalar_step executor (outside 64 (by decide)) (reader_line_fetch_64 base code) ?_
  simp_mmap_at
  simp only [reader_line_start_index_address]
  rw [←computed]
  refine runsWith_reader_scalar_step executor (outside 69 (by decide)) (reader_line_fetch_69 base code) ?_
  simp_mmap_at
  intro auxiliaryFlag
  refine runsWith_reader_scalar_step executor (outside 71 (by decide)) (reader_line_fetch_71 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 81 (by decide)) (reader_line_fetch_81 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 84 (by decide)) (reader_line_fetch_84 base code) ?_
  simp_mmap_at
  have order : index.toNat ≤ 2305843009213693949 ↔ ¬2305843009213693949 < index.toNat := by omega
  by_cases overflow : 2305843009213693949 < index.toNat
  all_goals
    simp only [order,overflow,not_true_eq_false,not_false_eq_true,↓reduceIte,Effects.All]
    have next := resume
    simp only [overflow,↓reduceIte] at next
    apply next <;> rfl

theorem reader_line_scaled_address (register : Reg64) (registers : Reg64s)
    (position : Std.Rco Int64) :
    (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩
      {base := none,idx := some ⟨register,.W64⟩,disp := .int64 16} registers position)=
      registers.get64 register*8#64+16#64 := by
  simp [AddrExpr.interp,ConstExpr.interp,BitVec.toAddressSize,BitVec.signed,
    BitVec.take,BitVec.ofInt_add,BitVec.ofInt_mul]

/-- The end-word path computes its guarded cell's byte offset with the real LEA. -/
theorem reader_line_end_offset_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (offset : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes) (outside : base+176 ≠ stop)
    (computed : offset=UInt64.ofBitVec (data.regs.rax.toBitVec*8#64+16#64))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rsi := offset} →
      runsWith execute stop post fuel ⟨current,base+184⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+176⟩ := by
  refine runsWith_reader_scalar_step executor outside (reader_line_fetch_176 base code) ?_
  simp_mmap_at
  simp only [reader_line_scaled_address,Reg64s.get64]
  rw [←computed]
  apply resume <;> rfl

/-- A short change table follows the real zero-default start-word branch. -/
theorem reader_line_start_short_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : base+135 ≠ stop ∧ base+139 ≠ stop)
    (short : data.regs.rsi.toNat ≤ 7)
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=data.regs → runsWith execute stop post fuel ⟨current,base+86⟩) :
    runsWith execute stop post (fuel+2) ⟨data,base+135⟩ := by
  refine runsWith_reader_scalar_step executor outside.1 (reader_line_fetch_135 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor outside.2 (reader_line_fetch_139 base code) ?_
  simp_mmap_at
  have equal : data.regs.rsi.toBitVec-7#64=0#64 ↔ data.regs.rsi.toNat=7 := by
    rw [bv_sub_zero_nat]
    rfl
  have guard : data.regs.rsi.toNat < 7 ∨ data.regs.rsi.toBitVec-7#64=0#64 := by
    rw [equal]
    omega
  simp only [guard,↓reduceIte,Effects.All]
  apply resume <;> rfl

/-- The start-word path computes its offset and checks the remaining byte capacity. -/
theorem reader_line_start_capacity_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (offset : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerLineBytes)
    (outside : ∀ pc : Nat, pc ∈ [135,139,141,149,153,156] → base+.ofNat pc ≠ stop)
    (long : 8 ≤ data.regs.rsi.toNat)
    (computed : offset=UInt64.ofBitVec (data.regs.rdi.toBitVec*8#64+16#64))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs={data.regs with rdi := offset,rsi := data.regs.rsi-8} →
      runsWith execute stop post fuel ⟨current,base+
        (if data.regs.rsi.toNat-8 < offset.toNat then 86 else 158)⟩) :
    runsWith execute stop post (fuel+6) ⟨data,base+135⟩ := by
  refine runsWith_reader_scalar_step executor (outside 135 (by decide)) (reader_line_fetch_135 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 139 (by decide)) (reader_line_fetch_139 base code) ?_
  simp_mmap_at
  have equal : data.regs.rsi.toBitVec-7#64=0#64 ↔ data.regs.rsi.toNat=7 := by
    rw [bv_sub_zero_nat]
    rfl
  have notShort : ¬(data.regs.rsi.toNat < 7 ∨ data.regs.rsi.toBitVec-7#64=0#64) := by
    rw [equal]
    omega
  simp only [notShort,↓reduceIte,Effects.All]
  refine runsWith_reader_scalar_step executor (outside 141 (by decide)) (reader_line_fetch_141 base code) ?_
  simp_mmap_at
  simp only [reader_line_scaled_address,Reg64s.get64]
  rw [←computed]
  refine runsWith_reader_scalar_step executor (outside 149 (by decide)) (reader_line_fetch_149 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 153 (by decide)) (reader_line_fetch_153 base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 156 (by decide)) (reader_line_fetch_156 base code) ?_
  simp_mmap_at
  have modular : (18446744073709551608+data.regs.rsi.toNat)%18446744073709551616=
      data.regs.rsi.toNat-8 := by
    have bound := data.regs.rsi.toNat_lt
    omega
  simp only [modular]
  split <;> rename_i guard
  all_goals
    simp only [Effects.All]
    have next := resume
    simp only [guard,↓reduceIte] at next
    apply next <;> rfl

/-- The caller's bounded row index makes the emitted five-times LEA exact. -/
theorem reader_line_end_index_nat (index : UInt64)
    (bounded : 5*index.toNat ≤ (2^64-1-16)/8) :
    (index.toBitVec+index.toBitVec*4#64).toNat=5*index.toNat := by
  simp only [BitVec.toNat_add,BitVec.toNat_mul,UInt64.toNat_toBitVec,
    show (4#64).toNat=4 by rfl]
  omega

/-- The nonzero-index predecessor LEA is exact under the same row bound. -/
theorem reader_line_start_index_nat (index : UInt64)
    (positive : 0 < index.toNat) (bounded : 5*index.toNat ≤ (2^64-1-16)/8) :
    (index.toBitVec+index.toBitVec*4#64+18446744073709551611#64).toNat=
      5*(index.toNat-1) := by
  rw [BitVec.toNat_add,reader_line_end_index_nat index bounded]
  change (5*index.toNat+18446744073709551611)%18446744073709551616=5*(index.toNat-1)
  have shifted : 5*index.toNat+18446744073709551611=
      18446744073709551616+5*(index.toNat-1) := by omega
  rw [shifted,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

/-- Every row supplied by a count-valid change table satisfies the machine index bound. -/
theorem reader_line_caller_bound (size count index : Nat)
    (fileBound : size < 2^63) (countValid : count ≤ (size-16)/8)
    (row : index < count/5) :
    5*index ≤ (2^64-1-16)/8 := by
  omega

end Mochi.Machine.Mread
