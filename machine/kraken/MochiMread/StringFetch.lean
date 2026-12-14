import MochiMread.StringCode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

theorem put_string_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem base=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := none, disp := ConstExpr.int64 0 })))⟩ := by
  change fetchWith decodeFillScalar mem base=_
  simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem put_string_fetch_4 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+4)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 4 (by decide) (by rfl)

theorem put_string_fetch_7 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchWith decodeStringScalar mem (base+7)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W8)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeStringScalar code 7 (by decide) (by rfl)

theorem put_string_fetch_10 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+10)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+128)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 10 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.z)) ((base+10)+2+Int64.ofInt (116))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_string_fetch_12 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+12)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121597 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 12 (by decide) (by rfl)

theorem put_string_fetch_19 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+19)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121622 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 19 (by decide) (by rfl)

theorem put_string_fetch_26 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+26)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 26 (by decide) (by rfl)

theorem put_string_fetch_31 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+31)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+79)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 31 (by decide)
  change some (⟨2,Kind.branch none ((base+31)+2+Int64.ofInt (46))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_string_fetch_33 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+33)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 4))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 33 (by decide) (by rfl)

theorem put_string_fetch_37 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+37)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 37 (by decide) (by rfl)

theorem put_string_fetch_48 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+48)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 48 (by decide) (by rfl)

theorem put_string_fetch_51 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+51)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 51 (by decide) (by rfl)

theorem put_string_fetch_55 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+55)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 55 (by decide) (by rfl)

theorem put_string_fetch_59 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+59)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rax, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 59 (by decide) (by rfl)

theorem put_string_fetch_63 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+63)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 63 (by decide) (by rfl)

theorem put_string_fetch_67 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+67)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121542 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 67 (by decide) (by rfl)

theorem put_string_fetch_74 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchWith decodeStringScalar mem (base+74)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W8)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeStringScalar code 74 (by decide) (by rfl)

theorem put_string_fetch_77 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+77)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+128)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 77 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.z)) ((base+77)+2+Int64.ofInt (49))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_string_fetch_79 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+79)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 79 (by decide) (by rfl)

theorem put_string_fetch_86 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+86)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+48)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 86 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.nz)) ((base+86)+2+Int64.ofInt (-40))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_string_fetch_88 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+88)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121553 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 88 (by decide) (by rfl)

theorem put_string_fetch_95 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+95)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 1))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 95 (by decide) (by rfl)

theorem put_string_fetch_96 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+96)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 96 (by decide) (by rfl)

theorem put_string_syscall_fetch_99 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    Syscall.fetch mem (base+99)=true := by
  apply Syscall.fetch_exact mem (base+99)
  · have byte := code 99 (by decide)
    change mem.get? (base.toBitVec+99#64)=some 0x0f at byte
    simpa only [Int64.toBitVec_add,show (99 : Int64).toBitVec=99#64 by rfl] using byte
  · have byte := code 100 (by decide)
    have address : (base+99).toBitVec+1=base.toBitVec+100#64 := by
      simp only [Int64.toBitVec_add,show (99 : Int64).toBitVec=99#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact byte

theorem put_string_fetch_101 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+101)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 101 (by decide) (by rfl)

theorem put_string_fetch_104 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+104)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) (base+129)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 104 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.le)) ((base+104)+2+Int64.ofInt (23))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_string_fetch_106 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+106)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 106 (by decide) (by rfl)

theorem put_string_fetch_109 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+109)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 109 (by decide) (by rfl)

theorem put_string_fetch_112 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+112)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+96)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 112 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.nz)) ((base+112)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_string_fetch_114 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+114)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 114 (by decide) (by rfl)

theorem put_string_fetch_116 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+116)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 116 (by decide) (by rfl)

theorem put_string_fetch_121 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+121)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+55)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 121 (by decide)
  change some (⟨2,Kind.branch none ((base+121)+2+Int64.ofInt (-68))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_string_fetch_123 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+123)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 5))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 123 (by decide) (by rfl)

theorem put_string_fetch_128 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+128)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 128 (by decide) (by rfl)

theorem put_string_fetch_129 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+129)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 129 (by decide) (by rfl)

theorem put_string_fetch_131 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+131)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 131 (by decide) (by rfl)

theorem put_string_fetch_136 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+136)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 136 (by decide) (by rfl)

theorem put_string_fetch_141 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+141)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 141 (by decide) (by rfl)

theorem put_string_syscall_fetch_144 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    Syscall.fetch mem (base+144)=true := by
  apply Syscall.fetch_exact mem (base+144)
  · have byte := code 144 (by decide)
    change mem.get? (base.toBitVec+144#64)=some 0x0f at byte
    simpa only [Int64.toBitVec_add,show (144 : Int64).toBitVec=144#64 by rfl] using byte
  · have byte := code 145 (by decide)
    have address : (base+144).toBitVec+1=base.toBitVec+145#64 := by
      simp only [Int64.toBitVec_add,show (144 : Int64).toBitVec=144#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact byte

theorem put_string_fetch_146 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putStringBytes) :
    fetchFillScalar mem (base+146)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+146)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 146 (by decide)
  change some (⟨2,Kind.branch none ((base+146)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_fetch_0
#print axioms Mochi.Machine.Mread.put_string_fetch_4
#print axioms Mochi.Machine.Mread.put_string_fetch_7
#print axioms Mochi.Machine.Mread.put_string_fetch_10
#print axioms Mochi.Machine.Mread.put_string_fetch_12
#print axioms Mochi.Machine.Mread.put_string_fetch_19
#print axioms Mochi.Machine.Mread.put_string_fetch_26
#print axioms Mochi.Machine.Mread.put_string_fetch_31
#print axioms Mochi.Machine.Mread.put_string_fetch_33
#print axioms Mochi.Machine.Mread.put_string_fetch_37
#print axioms Mochi.Machine.Mread.put_string_fetch_48
#print axioms Mochi.Machine.Mread.put_string_fetch_51
#print axioms Mochi.Machine.Mread.put_string_fetch_55
#print axioms Mochi.Machine.Mread.put_string_fetch_59
#print axioms Mochi.Machine.Mread.put_string_fetch_63
#print axioms Mochi.Machine.Mread.put_string_fetch_67
#print axioms Mochi.Machine.Mread.put_string_fetch_74
#print axioms Mochi.Machine.Mread.put_string_fetch_77
#print axioms Mochi.Machine.Mread.put_string_fetch_79
#print axioms Mochi.Machine.Mread.put_string_fetch_86
#print axioms Mochi.Machine.Mread.put_string_fetch_88
#print axioms Mochi.Machine.Mread.put_string_fetch_95
#print axioms Mochi.Machine.Mread.put_string_fetch_96
#print axioms Mochi.Machine.Mread.put_string_syscall_fetch_99
#print axioms Mochi.Machine.Mread.put_string_fetch_101
#print axioms Mochi.Machine.Mread.put_string_fetch_104
#print axioms Mochi.Machine.Mread.put_string_fetch_106
#print axioms Mochi.Machine.Mread.put_string_fetch_109
#print axioms Mochi.Machine.Mread.put_string_fetch_112
#print axioms Mochi.Machine.Mread.put_string_fetch_114
#print axioms Mochi.Machine.Mread.put_string_fetch_116
#print axioms Mochi.Machine.Mread.put_string_fetch_121
#print axioms Mochi.Machine.Mread.put_string_fetch_123
#print axioms Mochi.Machine.Mread.put_string_fetch_128
#print axioms Mochi.Machine.Mread.put_string_fetch_129
#print axioms Mochi.Machine.Mread.put_string_fetch_131
#print axioms Mochi.Machine.Mread.put_string_fetch_136
#print axioms Mochi.Machine.Mread.put_string_fetch_141
#print axioms Mochi.Machine.Mread.put_string_syscall_fetch_144
#print axioms Mochi.Machine.Mread.put_string_fetch_146
