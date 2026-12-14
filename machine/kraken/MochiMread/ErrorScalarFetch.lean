import MochiMread.ErrorFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

theorem die3_scalar_fetch_2 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+2)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 2 (by decide) (by rfl)

theorem die3_scalar_fetch_5 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+5)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 5 (by decide) (by rfl)

theorem die3_scalar_fetch_9 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+9)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 9 (by decide) (by rfl)

theorem die3_scalar_fetch_12 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+12)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 12 (by decide) (by rfl)

theorem die3_scalar_fetch_15 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+15)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-852)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 15 (by decide) (by rfl)

theorem die3_scalar_fetch_20 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+20)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 20 (by decide) (by rfl)

theorem die3_scalar_fetch_23 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+23)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-588)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 23 (by decide) (by rfl)

theorem die3_scalar_fetch_28 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+28)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 28 (by decide) (by rfl)

theorem die3_scalar_fetch_31 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+31)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (41))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 31 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+31)+2+Int64.ofInt (8))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_scalar_fetch_33 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+33)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 33 (by decide) (by rfl)

theorem die3_scalar_fetch_36 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+36)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-601)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 36 (by decide) (by rfl)

theorem die3_scalar_fetch_41 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+41)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 41 (by decide) (by rfl)

theorem die3_scalar_fetch_44 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+44)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (54))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 44 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+44)+2+Int64.ofInt (8))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_scalar_fetch_46 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+46)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 46 (by decide) (by rfl)

theorem die3_scalar_fetch_49 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+49)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-614)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 49 (by decide) (by rfl)

theorem die3_scalar_fetch_54 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+54)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 10))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 54 (by decide) (by rfl)

theorem die3_scalar_fetch_59 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+59)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-192)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 59 (by decide) (by rfl)

theorem die3_scalar_fetch_64 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+64)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2120985 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 64 (by decide) (by rfl)

theorem die3_scalar_fetch_71 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+71)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 71 (by decide) (by rfl)

theorem die3_scalar_fetch_74 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+74)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (135))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 74 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+74)+2+Int64.ofInt (59))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_scalar_fetch_76 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+76)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121005 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 76 (by decide) (by rfl)

theorem die3_scalar_fetch_83 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+83)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 2))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 83 (by decide) (by rfl)

theorem die3_scalar_fetch_88 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+88)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (104))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 88 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+88)+2+Int64.ofInt (14))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_scalar_fetch_90 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+90)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 6))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 90 (by decide) (by rfl)

theorem die3_scalar_fetch_96 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+96)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 96 (by decide) (by rfl)

theorem die3_scalar_fetch_99 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+99)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 99 (by decide) (by rfl)

theorem die3_scalar_fetch_102 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+102)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (135))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 102 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+102)+2+Int64.ofInt (31))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_scalar_fetch_104 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+104)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 104 (by decide) (by rfl)

theorem die3_scalar_fetch_111 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+111)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 111 (by decide) (by rfl)

theorem die3_scalar_fetch_114 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+114)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.g)) (base+Int64.ofInt (96))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 114 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.g)) ((base+114)+2+Int64.ofInt (-20))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_scalar_fetch_116 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+116)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 116 (by decide) (by rfl)

theorem die3_scalar_fetch_118 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+118)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 118 (by decide) (by rfl)

theorem die3_scalar_fetch_123 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+123)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 123 (by decide) (by rfl)

theorem die3_scalar_fetch_128 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+128)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 128 (by decide) (by rfl)

theorem die3_scalar_fetch_133 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+133)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (133))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 133 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+133)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_scalar_fetch_135 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+135)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 135 (by decide) (by rfl)

theorem die3_scalar_fetch_140 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+140)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 140 (by decide) (by rfl)

theorem die3_scalar_fetch_145 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+145)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 145 (by decide) (by rfl)

theorem die3_scalar_fetch_150 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchFillScalar mem (base+150)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (150))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 150 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+150)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die_scalar_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDieBytes) :
    fetchFillScalar mem (base+0)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem die_scalar_fetch_2 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDieBytes) :
    fetchFillScalar mem (base+2)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 2 (by decide) (by rfl)

theorem die_scalar_fetch_4 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDieBytes) :
    fetchFillScalar mem (base+4)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-169)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 4 (by decide) (by rfl)

theorem damaged_scalar_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDamagedBytes) :
    fetchFillScalar mem (base+0)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 4))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem damaged_scalar_fetch_5 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDamagedBytes) :
    fetchFillScalar mem (base+5)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 5 (by decide) (by rfl)

theorem damaged_scalar_fetch_7 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDamagedBytes) :
    fetchFillScalar mem (base+7)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rdi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 14978 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 7 (by decide) (by rfl)

theorem damaged_scalar_fetch_14 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDamagedBytes) :
    fetchFillScalar mem (base+14)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-35)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 14 (by decide) (by rfl)

end Mochi.Machine.Mread
