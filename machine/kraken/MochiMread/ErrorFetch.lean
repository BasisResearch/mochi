import MochiMread.ErrorDecoder

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

theorem die3_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+0)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 0 (by decide) (by rfl)

theorem die3_fetch_2 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+2)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 2 (by decide) (by rfl)

theorem die3_fetch_5 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+5)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 5 (by decide) (by rfl)

theorem die3_fetch_8 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+8)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 8 (by decide) (by rfl)

theorem die3_fetch_9 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+9)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 9 (by decide) (by rfl)

theorem die3_fetch_11 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+11)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 11 (by decide) (by rfl)

theorem die3_fetch_12 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+12)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 12 (by decide) (by rfl)

theorem die3_fetch_15 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+15)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-852)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 15 (by decide) (by rfl)

theorem die3_fetch_20 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+20)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 20 (by decide) (by rfl)

theorem die3_fetch_23 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+23)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-588)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 23 (by decide) (by rfl)

theorem die3_fetch_28 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+28)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 28 (by decide) (by rfl)

theorem die3_fetch_31 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+31)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (41))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 31 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+31)+2+Int64.ofInt (8))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_fetch_33 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+33)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 33 (by decide) (by rfl)

theorem die3_fetch_36 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+36)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-601)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 36 (by decide) (by rfl)

theorem die3_fetch_41 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+41)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 41 (by decide) (by rfl)

theorem die3_fetch_44 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+44)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (54))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 44 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+44)+2+Int64.ofInt (8))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_fetch_46 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+46)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 46 (by decide) (by rfl)

theorem die3_fetch_49 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+49)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-614)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 49 (by decide) (by rfl)

theorem die3_fetch_54 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+54)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 10))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 54 (by decide) (by rfl)

theorem die3_fetch_59 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+59)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-192)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 59 (by decide) (by rfl)

theorem die3_fetch_64 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+64)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2120985 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 64 (by decide) (by rfl)

theorem die3_fetch_71 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+71)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 71 (by decide) (by rfl)

theorem die3_fetch_74 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+74)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (135))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 74 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+74)+2+Int64.ofInt (59))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_fetch_76 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+76)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121005 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 76 (by decide) (by rfl)

theorem die3_fetch_83 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+83)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 2))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 83 (by decide) (by rfl)

theorem die3_fetch_88 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+88)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (104))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 88 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+88)+2+Int64.ofInt (14))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_fetch_90 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+90)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 6))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 90 (by decide) (by rfl)

theorem die3_fetch_96 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+96)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 96 (by decide) (by rfl)

theorem die3_fetch_99 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+99)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 99 (by decide) (by rfl)

theorem die3_fetch_102 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+102)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (135))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 102 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+102)+2+Int64.ofInt (31))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_fetch_104 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+104)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 104 (by decide) (by rfl)

theorem die3_fetch_109 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    Syscall.fetch mem (base+109)=true := by
  apply Syscall.fetch_exact mem (base+109)
  · simpa only [Int64.toBitVec_add,show (109 : Int64).toBitVec=109#64 by rfl,show readerDie3Bytes[109]! =0x0f by rfl] using code 109 (by decide)
  · have selected := code 110 (by decide)
    simpa only [Int64.toBitVec_add,show (109 : Int64).toBitVec=109#64 by rfl,
      show BitVec.ofNat 64 110=109#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerDie3Bytes[110]! =0x05 by rfl] using selected

theorem die3_fetch_111 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+111)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 111 (by decide) (by rfl)

theorem die3_fetch_114 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+114)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.g)) (base+Int64.ofInt (96))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 114 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.g)) ((base+114)+2+Int64.ofInt (-20))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_fetch_116 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+116)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 116 (by decide) (by rfl)

theorem die3_fetch_118 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+118)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 118 (by decide) (by rfl)

theorem die3_fetch_123 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+123)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 123 (by decide) (by rfl)

theorem die3_fetch_128 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+128)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 128 (by decide) (by rfl)

theorem die3_fetch_131 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    Syscall.fetch mem (base+131)=true := by
  apply Syscall.fetch_exact mem (base+131)
  · simpa only [Int64.toBitVec_add,show (131 : Int64).toBitVec=131#64 by rfl,show readerDie3Bytes[131]! =0x0f by rfl] using code 131 (by decide)
  · have selected := code 132 (by decide)
    simpa only [Int64.toBitVec_add,show (131 : Int64).toBitVec=131#64 by rfl,
      show BitVec.ofNat 64 132=131#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerDie3Bytes[132]! =0x05 by rfl] using selected

theorem die3_fetch_133 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+133)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (133))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 133 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+133)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die3_fetch_135 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+135)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 135 (by decide) (by rfl)

theorem die3_fetch_137 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+137)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.movsx (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W32)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 137 (by decide) (by rfl)

theorem die3_fetch_140 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+140)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 140 (by decide) (by rfl)

theorem die3_fetch_145 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+145)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 145 (by decide) (by rfl)

theorem die3_fetch_148 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    Syscall.fetch mem (base+148)=true := by
  apply Syscall.fetch_exact mem (base+148)
  · simpa only [Int64.toBitVec_add,show (148 : Int64).toBitVec=148#64 by rfl,show readerDie3Bytes[148]! =0x0f by rfl] using code 148 (by decide)
  · have selected := code 149 (by decide)
    simpa only [Int64.toBitVec_add,show (148 : Int64).toBitVec=148#64 by rfl,
      show BitVec.ofNat 64 149=148#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerDie3Bytes[149]! =0x05 by rfl] using selected

theorem die3_fetch_150 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDie3Bytes) :
    fetchWith decodeErrorScalar mem (base+150)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (150))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 150 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+150)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem die_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDieBytes) :
    fetchWith decodeErrorScalar mem (base+0)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 0 (by decide) (by rfl)

theorem die_fetch_2 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDieBytes) :
    fetchWith decodeErrorScalar mem (base+2)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 2 (by decide) (by rfl)

theorem die_fetch_4 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDieBytes) :
    fetchWith decodeErrorScalar mem (base+4)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-169)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 4 (by decide) (by rfl)

theorem damaged_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDamagedBytes) :
    fetchWith decodeErrorScalar mem (base+0)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 4))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 0 (by decide) (by rfl)

theorem damaged_fetch_5 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDamagedBytes) :
    fetchWith decodeErrorScalar mem (base+5)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 5 (by decide) (by rfl)

theorem damaged_fetch_7 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDamagedBytes) :
    fetchWith decodeErrorScalar mem (base+7)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rdi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 14978 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 7 (by decide) (by rfl)

theorem damaged_fetch_14 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerDamagedBytes) :
    fetchWith decodeErrorScalar mem (base+14)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-35)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 14 (by decide) (by rfl)

end Mochi.Machine.Mread
