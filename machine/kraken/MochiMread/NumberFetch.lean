import MochiMread.NumberDecoder
import MochiMread.OutputSyscall

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

theorem put_number_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+0)=some ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.imm (ConstExpr.int64 (-3689348814741910323)))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 0 (by decide) (by rfl)

theorem put_number_fetch_10 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+10)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 10 (by decide) (by rfl)

theorem put_number_fetch_11 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+11)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 11 (by decide) (by rfl)

theorem put_number_fetch_13 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+13)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r8) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-32) }))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 13 (by decide) (by rfl)

theorem put_number_fetch_18 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+18)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 7))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 18 (by decide) (by rfl)

theorem put_number_fetch_25 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+25)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 25 (by decide) (by rfl)

theorem put_number_fetch_36 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+36)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 36 (by decide) (by rfl)

theorem put_number_fetch_47 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+47)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 47 (by decide) (by rfl)

theorem put_number_fetch_58 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+58)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 58 (by decide) (by rfl)

theorem put_number_fetch_69 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+69)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 69 (by decide) (by rfl)

theorem put_number_fetch_80 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+80)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 80 (by decide) (by rfl)

theorem put_number_fetch_83 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+83)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 83 (by decide) (by rfl)

theorem put_number_fetch_87 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+87)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.mul (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 87 (by decide) (by rfl)

theorem put_number_fetch_90 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+90)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 90 (by decide) (by rfl)

theorem put_number_fetch_93 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+93)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 93 (by decide) (by rfl)

theorem put_number_fetch_97 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+97)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rcx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)),
        idx := some { reg := Reg64.rdx, scale := Width.W32 },
        disp := ConstExpr.int64 0 }))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 97 (by decide) (by rfl)

theorem put_number_fetch_101 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+101)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 101 (by decide) (by rfl)

theorem put_number_fetch_104 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+104)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 104 (by decide) (by rfl)

theorem put_number_fetch_107 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+107)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 107 (by decide) (by rfl)

theorem put_number_fetch_109 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+109)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 109 (by decide) (by rfl)

theorem put_number_fetch_112 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+112)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 48))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 112 (by decide) (by rfl)

theorem put_number_fetch_115 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+115)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 (-1) })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 115 (by decide) (by rfl)

theorem put_number_fetch_119 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+119)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 119 (by decide) (by rfl)

theorem put_number_fetch_122 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+122)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 122 (by decide) (by rfl)

theorem put_number_fetch_125 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+125)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 9))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 125 (by decide) (by rfl)

theorem put_number_fetch_129 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+129)=some ⟨2,Kind.branch (some (CondCode.a)) (base+80)⟩ := by
  apply fetchWith_of_loaded_at decodeNumberScalar code 129 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.a)) ((base+129)+2+Int64.ofInt (-51))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_fetch_131 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+131)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121318 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 131 (by decide) (by rfl)

theorem put_number_fetch_138 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+138)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r8) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rsp)),
        idx := some { reg := Reg64.rcx, scale := Width.W8 },
        disp := ConstExpr.int64 (-32) }))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 138 (by decide) (by rfl)

theorem put_number_fetch_143 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+143)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-33) }))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 143 (by decide) (by rfl)

theorem put_number_fetch_148 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+148)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rbx) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121333 }))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 148 (by decide) (by rfl)

theorem put_number_fetch_155 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+155)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 155 (by decide) (by rfl)

theorem put_number_fetch_159 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+159)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 159 (by decide) (by rfl)

theorem put_number_fetch_166 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+166)=some ⟨2,Kind.branch (some (CondCode.z)) (base+200)⟩ := by
  apply fetchWith_of_loaded_at decodeNumberScalar code 166 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.z)) ((base+166)+2+Int64.ofInt (32))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_fetch_168 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+168)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 168 (by decide) (by rfl)

theorem put_number_fetch_171 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+171)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 171 (by decide) (by rfl)

theorem put_number_fetch_175 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+175)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 175 (by decide) (by rfl)

theorem put_number_fetch_179 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+179)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.rbx)),
          idx := some { reg := Reg64.rax, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 179 (by decide) (by rfl)

theorem put_number_fetch_183 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+183)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121266 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 183 (by decide) (by rfl)

theorem put_number_fetch_190 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+190)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 190 (by decide) (by rfl)

theorem put_number_fetch_193 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+193)=some ⟨2,Kind.branch (some (CondCode.nz)) (base+155)⟩ := by
  apply fetchWith_of_loaded_at decodeNumberScalar code 193 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.nz)) ((base+193)+2+Int64.ofInt (-40))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_fetch_195 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+195)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 195 (by decide) (by rfl)

theorem put_number_fetch_196 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+196)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 196 (by decide) (by rfl)

theorem put_number_fetch_197 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+197)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 3))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 197 (by decide) (by rfl)

theorem put_number_fetch_200 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+200)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121281 }))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 200 (by decide) (by rfl)

theorem put_number_fetch_207 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+207)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 207 (by decide) (by rfl)

theorem put_number_fetch_212 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+212)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 1))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 212 (by decide) (by rfl)

theorem put_number_fetch_213 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+213)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 213 (by decide) (by rfl)

theorem put_number_fetch_224 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+224)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 224 (by decide) (by rfl)

theorem put_number_syscall_227 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    Syscall.fetch mem (base+227)=true := by
  apply Syscall.fetch_exact mem (base+227)
  · have byte := code 227 (by decide)
    change mem.get? (base.toBitVec+227#64)=some 0x0f at byte
    simpa only [Int64.toBitVec_add,show (227 : Int64).toBitVec=227#64 by rfl] using byte
  · have byte := code 228 (by decide)
    have address : (base+227).toBitVec+1=base.toBitVec+228#64 := by
      simp only [Int64.toBitVec_add,show (227 : Int64).toBitVec=227#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact byte

theorem put_number_fetch_229 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+229)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 229 (by decide) (by rfl)

theorem put_number_fetch_232 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+232)=some ⟨2,Kind.branch (some (CondCode.le)) (base+251)⟩ := by
  apply fetchWith_of_loaded_at decodeNumberScalar code 232 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.le)) ((base+232)+2+Int64.ofInt (17))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_fetch_234 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+234)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 234 (by decide) (by rfl)

theorem put_number_fetch_237 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+237)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 237 (by decide) (by rfl)

theorem put_number_fetch_240 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+240)=some ⟨2,Kind.branch (some (CondCode.nz)) (base+224)⟩ := by
  apply fetchWith_of_loaded_at decodeNumberScalar code 240 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.nz)) ((base+240)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_fetch_242 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+242)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 242 (by decide) (by rfl)

theorem put_number_fetch_244 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+244)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 244 (by decide) (by rfl)

theorem put_number_fetch_249 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+249)=some ⟨2,Kind.branch none (base+175)⟩ := by
  apply fetchWith_of_loaded_at decodeNumberScalar code 249 (by decide)
  change some (⟨2,Kind.branch none ((base+249)+2+Int64.ofInt (-76))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_fetch_251 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+251)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 251 (by decide) (by rfl)

theorem put_number_fetch_253 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+253)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 253 (by decide) (by rfl)

theorem put_number_fetch_258 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+258)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 258 (by decide) (by rfl)

theorem put_number_fetch_263 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+263)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeNumberScalar code 263 (by decide) (by rfl)

theorem put_number_syscall_266 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    Syscall.fetch mem (base+266)=true := by
  apply Syscall.fetch_exact mem (base+266)
  · have byte := code 266 (by decide)
    change mem.get? (base.toBitVec+266#64)=some 0x0f at byte
    simpa only [Int64.toBitVec_add,show (266 : Int64).toBitVec=266#64 by rfl] using byte
  · have byte := code 267 (by decide)
    have address : (base+266).toBitVec+1=base.toBitVec+267#64 := by
      simp only [Int64.toBitVec_add,show (266 : Int64).toBitVec=266#64 by rfl,BitVec.add_assoc]
      rfl
    rw [address]
    exact byte

theorem put_number_fetch_268 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchWith decodeNumberScalar mem (base+268)=some ⟨2,Kind.branch none (base+268)⟩ := by
  apply fetchWith_of_loaded_at decodeNumberScalar code 268 (by decide)
  change some (⟨2,Kind.branch none ((base+268)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_fetch_0
#print axioms Mochi.Machine.Mread.put_number_fetch_10
#print axioms Mochi.Machine.Mread.put_number_fetch_11
#print axioms Mochi.Machine.Mread.put_number_fetch_13
#print axioms Mochi.Machine.Mread.put_number_fetch_18
#print axioms Mochi.Machine.Mread.put_number_fetch_25
#print axioms Mochi.Machine.Mread.put_number_fetch_36
#print axioms Mochi.Machine.Mread.put_number_fetch_47
#print axioms Mochi.Machine.Mread.put_number_fetch_58
#print axioms Mochi.Machine.Mread.put_number_fetch_69
#print axioms Mochi.Machine.Mread.put_number_fetch_80
#print axioms Mochi.Machine.Mread.put_number_fetch_83
#print axioms Mochi.Machine.Mread.put_number_fetch_87
#print axioms Mochi.Machine.Mread.put_number_fetch_90
#print axioms Mochi.Machine.Mread.put_number_fetch_93
#print axioms Mochi.Machine.Mread.put_number_fetch_97
#print axioms Mochi.Machine.Mread.put_number_fetch_101
#print axioms Mochi.Machine.Mread.put_number_fetch_104
#print axioms Mochi.Machine.Mread.put_number_fetch_107
#print axioms Mochi.Machine.Mread.put_number_fetch_109
#print axioms Mochi.Machine.Mread.put_number_fetch_112
#print axioms Mochi.Machine.Mread.put_number_fetch_115
#print axioms Mochi.Machine.Mread.put_number_fetch_119
#print axioms Mochi.Machine.Mread.put_number_fetch_122
#print axioms Mochi.Machine.Mread.put_number_fetch_125
#print axioms Mochi.Machine.Mread.put_number_fetch_129
#print axioms Mochi.Machine.Mread.put_number_fetch_131
#print axioms Mochi.Machine.Mread.put_number_fetch_138
#print axioms Mochi.Machine.Mread.put_number_fetch_143
#print axioms Mochi.Machine.Mread.put_number_fetch_148
#print axioms Mochi.Machine.Mread.put_number_fetch_155
#print axioms Mochi.Machine.Mread.put_number_fetch_159
#print axioms Mochi.Machine.Mread.put_number_fetch_166
#print axioms Mochi.Machine.Mread.put_number_fetch_168
#print axioms Mochi.Machine.Mread.put_number_fetch_171
#print axioms Mochi.Machine.Mread.put_number_fetch_175
#print axioms Mochi.Machine.Mread.put_number_fetch_179
#print axioms Mochi.Machine.Mread.put_number_fetch_183
#print axioms Mochi.Machine.Mread.put_number_fetch_190
#print axioms Mochi.Machine.Mread.put_number_fetch_193
#print axioms Mochi.Machine.Mread.put_number_fetch_195
#print axioms Mochi.Machine.Mread.put_number_fetch_196
#print axioms Mochi.Machine.Mread.put_number_fetch_197
#print axioms Mochi.Machine.Mread.put_number_fetch_200
#print axioms Mochi.Machine.Mread.put_number_fetch_207
#print axioms Mochi.Machine.Mread.put_number_fetch_212
#print axioms Mochi.Machine.Mread.put_number_fetch_213
#print axioms Mochi.Machine.Mread.put_number_fetch_224
#print axioms Mochi.Machine.Mread.put_number_syscall_227
#print axioms Mochi.Machine.Mread.put_number_fetch_229
#print axioms Mochi.Machine.Mread.put_number_fetch_232
#print axioms Mochi.Machine.Mread.put_number_fetch_234
#print axioms Mochi.Machine.Mread.put_number_fetch_237
#print axioms Mochi.Machine.Mread.put_number_fetch_240
#print axioms Mochi.Machine.Mread.put_number_fetch_242
#print axioms Mochi.Machine.Mread.put_number_fetch_244
#print axioms Mochi.Machine.Mread.put_number_fetch_249
#print axioms Mochi.Machine.Mread.put_number_fetch_251
#print axioms Mochi.Machine.Mread.put_number_fetch_253
#print axioms Mochi.Machine.Mread.put_number_fetch_258
#print axioms Mochi.Machine.Mread.put_number_fetch_263
#print axioms Mochi.Machine.Mread.put_number_syscall_266
#print axioms Mochi.Machine.Mread.put_number_fetch_268
