import MochiMread.OutputSyscall

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def putCharBytes : List UInt8 := [72, 139, 21, 217, 93, 32, 0, 65, 137, 249, 72, 129, 250, 0, 0, 1, 0, 116, 29, 72, 141, 66, 1, 76, 141, 5, 226, 93, 32, 0, 69, 136, 12, 16, 72, 137, 5, 183, 93, 32, 0, 195, 102, 15, 31, 68, 0, 0, 76, 141, 5, 201, 93, 32, 0, 191, 1, 0, 0, 0, 76, 137, 198, 144, 72, 137, 248, 15, 5, 72, 133, 192, 126, 25, 72, 1, 198, 72, 41, 194, 117, 238, 184, 1, 0, 0, 0, 69, 136, 12, 16, 72, 137, 5, 126, 93, 32, 0, 195, 49, 246, 184, 231, 0, 0, 0, 191, 3, 0, 0, 0, 72, 137, 242, 15, 5, 235, 254]

theorem put_char_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem base=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121177 }))))⟩ := by
  change fetchWith decodeFillScalar mem base=_
  simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem put_char_fetch_7 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+7)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 7 (by decide) (by rfl)

theorem put_char_fetch_10 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+10)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 10 (by decide) (by rfl)

theorem put_char_fetch_17 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+17)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+48)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 17 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.z)) ((base+17)+2+Int64.ofInt (29))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_char_fetch_19 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+19)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rax) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 1 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 19 (by decide) (by rfl)

theorem put_char_fetch_23 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+23)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r8) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121186 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 23 (by decide) (by rfl)

theorem put_char_fetch_30 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+30)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r8)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 30 (by decide) (by rfl)

theorem put_char_fetch_34 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+34)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121143 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 34 (by decide) (by rfl)

theorem put_char_fetch_41 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+41)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 41 (by decide) (by rfl)

theorem put_char_fetch_42 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+42)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 6))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 42 (by decide) (by rfl)

theorem put_char_fetch_48 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+48)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r8) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121161 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 48 (by decide) (by rfl)

theorem put_char_fetch_55 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+55)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 55 (by decide) (by rfl)

theorem put_char_fetch_60 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+60)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 60 (by decide) (by rfl)

theorem put_char_fetch_63 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+63)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 1))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 63 (by decide) (by rfl)

theorem put_char_fetch_64 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+64)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 64 (by decide) (by rfl)

theorem put_char_syscall_67 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec putCharBytes) : kernelCpu ⟨data,base+67⟩=none := by
  apply kernel_cpu_current_syscall
  apply fetch_exact
  · have byte := code 67 (by decide)
    change data.dmem.get? (base.toBitVec+67#64)=some 0x0f at byte
    simpa only [Int64.toBitVec_add,show (67 : Int64).toBitVec=67#64 by rfl] using byte
  · have byte := code 68 (by decide)
    have address : (base+67).toBitVec+1=base.toBitVec+68#64 := by
      simp only [Int64.toBitVec_add,show (67 : Int64).toBitVec=67#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact byte

theorem put_char_fetch_69 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+69)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 69 (by decide) (by rfl)

theorem put_char_fetch_72 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+72)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) (base+99)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 72 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.le)) ((base+72)+2+Int64.ofInt (25))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_char_fetch_74 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+74)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 74 (by decide) (by rfl)

theorem put_char_fetch_77 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+77)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 77 (by decide) (by rfl)

theorem put_char_fetch_80 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+80)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+64)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 80 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.nz)) ((base+80)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_char_fetch_82 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+82)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 82 (by decide) (by rfl)

theorem put_char_fetch_87 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+87)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r8)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 87 (by decide) (by rfl)

theorem put_char_fetch_91 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+91)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121086 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 91 (by decide) (by rfl)

theorem put_char_fetch_98 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+98)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 98 (by decide) (by rfl)

theorem put_char_fetch_99 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+99)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 99 (by decide) (by rfl)

theorem put_char_fetch_101 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+101)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 101 (by decide) (by rfl)

theorem put_char_fetch_106 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+106)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 106 (by decide) (by rfl)

theorem put_char_fetch_111 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+111)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 111 (by decide) (by rfl)

theorem put_char_syscall_114 (data : MachineData) (base : Int64)
    (code : BytesAt data.dmem base.toBitVec putCharBytes) : kernelCpu ⟨data,base+114⟩=none := by
  apply kernel_cpu_current_syscall
  apply fetch_exact
  · have byte := code 114 (by decide)
    change data.dmem.get? (base.toBitVec+114#64)=some 0x0f at byte
    simpa only [Int64.toBitVec_add,show (114 : Int64).toBitVec=114#64 by rfl] using byte
  · have byte := code 115 (by decide)
    have address : (base+114).toBitVec+1=base.toBitVec+115#64 := by
      simp only [Int64.toBitVec_add,show (114 : Int64).toBitVec=114#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact byte

theorem put_char_fetch_116 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putCharBytes) :
    fetchFillScalar mem (base+116)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+116)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 116 (by decide)
  change some (⟨2,Kind.branch none ((base+116)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

end Mochi.Machine.Mread.Syscall
