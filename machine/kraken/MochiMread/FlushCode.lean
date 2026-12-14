import MochiMread.SyscallArchitecture

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap

def flushBytes : List UInt8 := [72, 139, 21, 153, 96, 32, 0, 72, 133, 210, 116, 60, 72, 141, 53, 173, 96, 32, 0, 191, 1, 0, 0, 0, 235, 14, 102, 15, 31, 68, 0, 0, 72, 1, 198, 72, 41, 194, 116, 32, 72, 137, 248, 15, 5, 72, 133, 192, 127, 238, 49, 246, 184, 231, 0, 0, 0, 191, 3, 0, 0, 0, 72, 137, 242, 15, 5, 235, 254, 15, 31, 0, 72, 199, 5, 77, 96, 32, 0, 0, 0, 0, 0, 195]

theorem flush_syscall_fetch_43 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) : fetch mem (base+43)=true := by
  apply fetch_exact
  · have loaded := code 43 (by decide)
    change mem.get? (base.toBitVec+BitVec.ofNat 64 43)=some 0x0f at loaded
    simpa only [Int64.toBitVec_add,show (43 : Int64).toBitVec=43#64 by rfl] using loaded
  · have loaded := code 44 (by decide)
    have address : (base+43).toBitVec+1=base.toBitVec+44#64 := by
      simp only [Int64.toBitVec_add,show (43 : Int64).toBitVec=43#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact loaded

theorem flush_syscall_fetch_65 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) : fetch mem (base+65)=true := by
  apply fetch_exact
  · have loaded := code 65 (by decide)
    change mem.get? (base.toBitVec+BitVec.ofNat 64 65)=some 0x0f at loaded
    simpa only [Int64.toBitVec_add,show (65 : Int64).toBitVec=65#64 by rfl] using loaded
  · have loaded := code 66 (by decide)
    have address : (base+65).toBitVec+1=base.toBitVec+66#64 := by
      simp only [Int64.toBitVec_add,show (65 : Int64).toBitVec=65#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact loaded

end Mochi.Machine.Mread.Syscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding

theorem flush_scalar_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem base=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121881 }))))⟩ := by
  change fetchWith decodeFillScalar mem base=_
  simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem flush_scalar_fetch_7 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+7)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 7 (by decide) (by rfl)

theorem flush_scalar_fetch_10 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+10)=some ⟨2,Kind.branch (some (CondCode.z)) (base+72)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 10 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.z)) ((base+10)+2+Int64.ofInt (60))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem flush_scalar_fetch_12 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+12)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121901 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 12 (by decide) (by rfl)

theorem flush_scalar_fetch_19 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+19)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 19 (by decide) (by rfl)

theorem flush_scalar_fetch_24 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+24)=some ⟨2,Kind.branch none (base+40)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 24 (by decide)
  change some (⟨2,Kind.branch none ((base+24)+2+Int64.ofInt (14))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem flush_scalar_fetch_26 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+26)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 6))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 26 (by decide) (by rfl)

theorem flush_scalar_fetch_32 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+32)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 32 (by decide) (by rfl)

theorem flush_scalar_fetch_35 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+35)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 35 (by decide) (by rfl)

theorem flush_scalar_fetch_38 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+38)=some ⟨2,Kind.branch (some (CondCode.z)) (base+72)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 38 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.z)) ((base+38)+2+Int64.ofInt (32))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem flush_scalar_fetch_40 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+40)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 40 (by decide) (by rfl)

theorem flush_scalar_fetch_45 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+45)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 45 (by decide) (by rfl)

theorem flush_scalar_fetch_48 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+48)=some ⟨2,Kind.branch (some (CondCode.g)) (base+32)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 48 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.g)) ((base+48)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem flush_scalar_fetch_50 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+50)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 50 (by decide) (by rfl)

theorem flush_scalar_fetch_52 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+52)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 52 (by decide) (by rfl)

theorem flush_scalar_fetch_57 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+57)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 57 (by decide) (by rfl)

theorem flush_scalar_fetch_62 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+62)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 62 (by decide) (by rfl)

theorem flush_scalar_fetch_67 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+67)=some ⟨2,Kind.branch none (base+67)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 67 (by decide)
  change some (⟨2,Kind.branch none ((base+67)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem flush_scalar_fetch_69 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+69)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 3))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 69 (by decide) (by rfl)

theorem flush_scalar_fetch_72 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+72)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121805 })
      (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 72 (by decide) (by rfl)

theorem flush_scalar_fetch_83 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec flushBytes) :
    fetchFillScalar mem (base+83)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 83 (by decide) (by rfl)

end Mochi.Machine.Mread.Syscall
