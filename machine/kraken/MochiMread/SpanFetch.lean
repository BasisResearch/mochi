import MochiMread.SpanBitReset

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

theorem span_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+0)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem span_fetch_3 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+3)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2115806 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 3 (by decide) (by rfl)

theorem span_fetch_10 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+10)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 10 (by decide) (by rfl)

theorem span_fetch_13 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+13)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 13 (by decide) (by rfl)

theorem span_fetch_16 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+16)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 7))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 16 (by decide) (by rfl)

theorem span_fetch_20 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+20)=some ⟨6,Kind.branch (some (CondCode.be)) (base+Int64.ofInt 184)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 20 (by decide)
  change some (⟨6,Kind.branch (some (CondCode.be)) ((base+20)+6+Int64.ofInt (158))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem span_fetch_26 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+26)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 (-8) }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 26 (by decide) (by rfl)

theorem span_fetch_30 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+30)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.imm (ConstExpr.int64 7))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 30 (by decide) (by rfl)

theorem span_fetch_34 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+34)=some ⟨6,Kind.branch (some (CondCode.be)) (base+Int64.ofInt 184)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 34 (by decide)
  change some (⟨6,Kind.branch (some (CondCode.be)) ((base+34)+6+Int64.ofInt (144))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem span_fetch_40 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+40)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2115761 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 40 (by decide) (by rfl)

theorem span_fetch_47 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+47)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 8))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 47 (by decide) (by rfl)

theorem span_fetch_52 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+52)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 52 (by decide) (by rfl)

theorem span_fetch_56 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+56)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 2))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 56 (by decide) (by rfl)

theorem span_fetch_60 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+60)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-1569)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 60 (by decide) (by rfl)

theorem span_fetch_65 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+65)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 65 (by decide) (by rfl)

theorem span_fetch_68 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+68)=some ⟨2,Kind.branch (some (CondCode.c)) (base+Int64.ofInt 184)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 68 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.c)) ((base+68)+2+Int64.ofInt (114))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem span_fetch_70 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+70)=some ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.imm (ConstExpr.int64 4611686018427387903))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 70 (by decide) (by rfl)

theorem span_fetch_80 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+80)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 80 (by decide) (by rfl)

theorem span_fetch_83 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+83)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.and
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 83 (by decide) (by rfl)

theorem span_fetch_86 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+86)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 86 (by decide) (by rfl)

theorem span_fetch_89 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+89)=some ⟨2,Kind.branch (some (CondCode.nc)) (base+Int64.ofInt 184)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 89 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.nc)) ((base+89)+2+Int64.ofInt (93))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem span_fetch_91 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+91)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 91 (by decide) (by rfl)

theorem span_fetch_94 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+94)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 94 (by decide) (by rfl)

theorem span_fetch_96 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+96)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := none, idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 16 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 96 (by decide) (by rfl)

theorem span_fetch_104 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+104)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 104 (by decide) (by rfl)

theorem span_fetch_107 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+107)=some ⟨2,Kind.branch (some (CondCode.c)) (base+Int64.ofInt 114)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 107 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.c)) ((base+107)+2+Int64.ofInt (5))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem span_fetch_109 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+109)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-1618)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 109 (by decide) (by rfl)

theorem span_fetch_114 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+114)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := none, disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 114 (by decide) (by rfl)

theorem span_fetch_117 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+117)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2115692 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 117 (by decide) (by rfl)

theorem span_fetch_124 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+124)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 7))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 124 (by decide) (by rfl)

theorem span_fetch_128 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+128)=some ⟨2,Kind.branch (some (CondCode.be)) (base+Int64.ofInt 176)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 128 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.be)) ((base+128)+2+Int64.ofInt (46))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem span_fetch_130 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+130)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := none, idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 24 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 130 (by decide) (by rfl)

theorem span_fetch_138 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+138)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 8))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 138 (by decide) (by rfl)

theorem span_fetch_142 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+142)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 142 (by decide) (by rfl)

theorem span_fetch_145 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+145)=some ⟨2,Kind.branch (some (CondCode.c)) (base+Int64.ofInt 176)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 145 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.c)) ((base+145)+2+Int64.ofInt (29))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem span_fetch_147 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+147)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-1656)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 147 (by decide) (by rfl)

theorem span_fetch_152 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+152)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 152 (by decide) (by rfl)

theorem span_fetch_155 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+155)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 63))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 155 (by decide) (by rfl)

theorem span_fetch_164 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+164)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 164 (by decide) (by rfl)

theorem span_fetch_167 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+167)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 167 (by decide) (by rfl)

theorem span_fetch_168 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+168)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 8))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 168 (by decide) (by rfl)

theorem span_fetch_176 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+176)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 176 (by decide) (by rfl)

theorem span_fetch_178 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+178)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 178 (by decide) (by rfl)

theorem span_fetch_180 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+180)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 180 (by decide) (by rfl)

theorem span_fetch_183 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+183)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 183 (by decide) (by rfl)

theorem span_fetch_184 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerSpanBytes) :
    fetchFillScalar mem (base+184)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-893)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 184 (by decide) (by rfl)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_fetch_0
#print axioms Mochi.Machine.Mread.span_fetch_3
#print axioms Mochi.Machine.Mread.span_fetch_10
#print axioms Mochi.Machine.Mread.span_fetch_13
#print axioms Mochi.Machine.Mread.span_fetch_16
#print axioms Mochi.Machine.Mread.span_fetch_20
#print axioms Mochi.Machine.Mread.span_fetch_26
#print axioms Mochi.Machine.Mread.span_fetch_30
#print axioms Mochi.Machine.Mread.span_fetch_34
#print axioms Mochi.Machine.Mread.span_fetch_40
#print axioms Mochi.Machine.Mread.span_fetch_47
#print axioms Mochi.Machine.Mread.span_fetch_52
#print axioms Mochi.Machine.Mread.span_fetch_56
#print axioms Mochi.Machine.Mread.span_fetch_60
#print axioms Mochi.Machine.Mread.span_fetch_65
#print axioms Mochi.Machine.Mread.span_fetch_68
#print axioms Mochi.Machine.Mread.span_fetch_70
#print axioms Mochi.Machine.Mread.span_fetch_80
#print axioms Mochi.Machine.Mread.span_fetch_83
#print axioms Mochi.Machine.Mread.span_fetch_86
#print axioms Mochi.Machine.Mread.span_fetch_89
#print axioms Mochi.Machine.Mread.span_fetch_91
#print axioms Mochi.Machine.Mread.span_fetch_94
#print axioms Mochi.Machine.Mread.span_fetch_96
#print axioms Mochi.Machine.Mread.span_fetch_104
#print axioms Mochi.Machine.Mread.span_fetch_107
#print axioms Mochi.Machine.Mread.span_fetch_109
#print axioms Mochi.Machine.Mread.span_fetch_114
#print axioms Mochi.Machine.Mread.span_fetch_117
#print axioms Mochi.Machine.Mread.span_fetch_124
#print axioms Mochi.Machine.Mread.span_fetch_128
#print axioms Mochi.Machine.Mread.span_fetch_130
#print axioms Mochi.Machine.Mread.span_fetch_138
#print axioms Mochi.Machine.Mread.span_fetch_142
#print axioms Mochi.Machine.Mread.span_fetch_145
#print axioms Mochi.Machine.Mread.span_fetch_147
#print axioms Mochi.Machine.Mread.span_fetch_152
#print axioms Mochi.Machine.Mread.span_fetch_155
#print axioms Mochi.Machine.Mread.span_fetch_164
#print axioms Mochi.Machine.Mread.span_fetch_167
#print axioms Mochi.Machine.Mread.span_fetch_168
#print axioms Mochi.Machine.Mread.span_fetch_176
#print axioms Mochi.Machine.Mread.span_fetch_178
#print axioms Mochi.Machine.Mread.span_fetch_180
#print axioms Mochi.Machine.Mread.span_fetch_183
#print axioms Mochi.Machine.Mread.span_fetch_184
