import MochiMread.NumberFetch

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

theorem put_number_original_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+0)=some ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.imm (ConstExpr.int64 (-3689348814741910323)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem put_number_original_fetch_11 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+11)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 11 (by decide) (by rfl)

theorem put_number_original_fetch_13 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+13)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r8) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-32) }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 13 (by decide) (by rfl)

theorem put_number_original_fetch_18 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+18)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 7))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 18 (by decide) (by rfl)

theorem put_number_original_fetch_25 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+25)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 25 (by decide) (by rfl)

theorem put_number_original_fetch_36 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+36)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 36 (by decide) (by rfl)

theorem put_number_original_fetch_47 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+47)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 47 (by decide) (by rfl)

theorem put_number_original_fetch_58 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+58)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 58 (by decide) (by rfl)

theorem put_number_original_fetch_69 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+69)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 69 (by decide) (by rfl)

theorem put_number_original_fetch_80 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+80)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 80 (by decide) (by rfl)

theorem put_number_original_fetch_83 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+83)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 83 (by decide) (by rfl)

theorem put_number_original_fetch_90 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+90)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 90 (by decide) (by rfl)

theorem put_number_original_fetch_93 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+93)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 93 (by decide) (by rfl)

theorem put_number_original_fetch_97 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+97)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rcx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)),
        idx := some { reg := Reg64.rdx, scale := Width.W32 },
        disp := ConstExpr.int64 0 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 97 (by decide) (by rfl)

theorem put_number_original_fetch_101 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+101)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 101 (by decide) (by rfl)

theorem put_number_original_fetch_104 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+104)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 104 (by decide) (by rfl)

theorem put_number_original_fetch_107 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+107)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 107 (by decide) (by rfl)

theorem put_number_original_fetch_109 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+109)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 109 (by decide) (by rfl)

theorem put_number_original_fetch_112 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+112)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 48))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 112 (by decide) (by rfl)

theorem put_number_original_fetch_115 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+115)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 (-1) })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 115 (by decide) (by rfl)

theorem put_number_original_fetch_119 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+119)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 119 (by decide) (by rfl)

theorem put_number_original_fetch_122 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+122)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 122 (by decide) (by rfl)

theorem put_number_original_fetch_125 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+125)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 9))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 125 (by decide) (by rfl)

theorem put_number_original_fetch_129 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+129)=some ⟨2,Kind.branch (some (CondCode.a)) (base+80)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 129 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.a)) ((base+129)+2+Int64.ofInt (-51))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_original_fetch_131 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+131)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121318 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 131 (by decide) (by rfl)

theorem put_number_original_fetch_138 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+138)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r8) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rsp)),
        idx := some { reg := Reg64.rcx, scale := Width.W8 },
        disp := ConstExpr.int64 (-32) }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 138 (by decide) (by rfl)

theorem put_number_original_fetch_143 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+143)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-33) }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 143 (by decide) (by rfl)

theorem put_number_original_fetch_148 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+148)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rbx) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121333 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 148 (by decide) (by rfl)

theorem put_number_original_fetch_155 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+155)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 155 (by decide) (by rfl)

theorem put_number_original_fetch_159 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+159)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 159 (by decide) (by rfl)

theorem put_number_original_fetch_166 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+166)=some ⟨2,Kind.branch (some (CondCode.z)) (base+200)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 166 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.z)) ((base+166)+2+Int64.ofInt (32))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_original_fetch_168 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+168)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 168 (by decide) (by rfl)

theorem put_number_original_fetch_171 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+171)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 171 (by decide) (by rfl)

theorem put_number_original_fetch_175 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+175)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 175 (by decide) (by rfl)

theorem put_number_original_fetch_179 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+179)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.rbx)),
          idx := some { reg := Reg64.rax, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 179 (by decide) (by rfl)

theorem put_number_original_fetch_183 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+183)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121266 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 183 (by decide) (by rfl)

theorem put_number_original_fetch_190 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+190)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 190 (by decide) (by rfl)

theorem put_number_original_fetch_193 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+193)=some ⟨2,Kind.branch (some (CondCode.nz)) (base+155)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 193 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.nz)) ((base+193)+2+Int64.ofInt (-40))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_original_fetch_196 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+196)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 196 (by decide) (by rfl)

theorem put_number_original_fetch_197 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+197)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 3))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 197 (by decide) (by rfl)

theorem put_number_original_fetch_200 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+200)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2121281 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 200 (by decide) (by rfl)

theorem put_number_original_fetch_207 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+207)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 207 (by decide) (by rfl)

theorem put_number_original_fetch_212 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+212)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 1))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 212 (by decide) (by rfl)

theorem put_number_original_fetch_213 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+213)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 213 (by decide) (by rfl)

theorem put_number_original_fetch_224 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+224)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 224 (by decide) (by rfl)

theorem put_number_original_fetch_229 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+229)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 229 (by decide) (by rfl)

theorem put_number_original_fetch_232 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+232)=some ⟨2,Kind.branch (some (CondCode.le)) (base+251)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 232 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.le)) ((base+232)+2+Int64.ofInt (17))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_original_fetch_234 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+234)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 234 (by decide) (by rfl)

theorem put_number_original_fetch_237 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+237)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 237 (by decide) (by rfl)

theorem put_number_original_fetch_240 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+240)=some ⟨2,Kind.branch (some (CondCode.nz)) (base+224)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 240 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.nz)) ((base+240)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_original_fetch_242 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+242)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 242 (by decide) (by rfl)

theorem put_number_original_fetch_244 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+244)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 244 (by decide) (by rfl)

theorem put_number_original_fetch_249 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+249)=some ⟨2,Kind.branch none (base+175)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 249 (by decide)
  change some (⟨2,Kind.branch none ((base+249)+2+Int64.ofInt (-76))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_number_original_fetch_251 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+251)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 251 (by decide) (by rfl)

theorem put_number_original_fetch_253 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+253)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 253 (by decide) (by rfl)

theorem put_number_original_fetch_258 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+258)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 258 (by decide) (by rfl)

theorem put_number_original_fetch_263 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+263)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 263 (by decide) (by rfl)

theorem put_number_original_fetch_268 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec putNumberBytes) :
    fetchFillScalar mem (base+268)=some ⟨2,Kind.branch none (base+268)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 268 (by decide)
  change some (⟨2,Kind.branch none ((base+268)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_original_fetch_0
#print axioms Mochi.Machine.Mread.put_number_original_fetch_11
#print axioms Mochi.Machine.Mread.put_number_original_fetch_13
#print axioms Mochi.Machine.Mread.put_number_original_fetch_18
#print axioms Mochi.Machine.Mread.put_number_original_fetch_25
#print axioms Mochi.Machine.Mread.put_number_original_fetch_36
#print axioms Mochi.Machine.Mread.put_number_original_fetch_47
#print axioms Mochi.Machine.Mread.put_number_original_fetch_58
#print axioms Mochi.Machine.Mread.put_number_original_fetch_69
#print axioms Mochi.Machine.Mread.put_number_original_fetch_80
#print axioms Mochi.Machine.Mread.put_number_original_fetch_83
#print axioms Mochi.Machine.Mread.put_number_original_fetch_90
#print axioms Mochi.Machine.Mread.put_number_original_fetch_93
#print axioms Mochi.Machine.Mread.put_number_original_fetch_97
#print axioms Mochi.Machine.Mread.put_number_original_fetch_101
#print axioms Mochi.Machine.Mread.put_number_original_fetch_104
#print axioms Mochi.Machine.Mread.put_number_original_fetch_107
#print axioms Mochi.Machine.Mread.put_number_original_fetch_109
#print axioms Mochi.Machine.Mread.put_number_original_fetch_112
#print axioms Mochi.Machine.Mread.put_number_original_fetch_115
#print axioms Mochi.Machine.Mread.put_number_original_fetch_119
#print axioms Mochi.Machine.Mread.put_number_original_fetch_122
#print axioms Mochi.Machine.Mread.put_number_original_fetch_125
#print axioms Mochi.Machine.Mread.put_number_original_fetch_129
#print axioms Mochi.Machine.Mread.put_number_original_fetch_131
#print axioms Mochi.Machine.Mread.put_number_original_fetch_138
#print axioms Mochi.Machine.Mread.put_number_original_fetch_143
#print axioms Mochi.Machine.Mread.put_number_original_fetch_148
#print axioms Mochi.Machine.Mread.put_number_original_fetch_155
#print axioms Mochi.Machine.Mread.put_number_original_fetch_159
#print axioms Mochi.Machine.Mread.put_number_original_fetch_166
#print axioms Mochi.Machine.Mread.put_number_original_fetch_168
#print axioms Mochi.Machine.Mread.put_number_original_fetch_171
#print axioms Mochi.Machine.Mread.put_number_original_fetch_175
#print axioms Mochi.Machine.Mread.put_number_original_fetch_179
#print axioms Mochi.Machine.Mread.put_number_original_fetch_183
#print axioms Mochi.Machine.Mread.put_number_original_fetch_190
#print axioms Mochi.Machine.Mread.put_number_original_fetch_193
#print axioms Mochi.Machine.Mread.put_number_original_fetch_196
#print axioms Mochi.Machine.Mread.put_number_original_fetch_197
#print axioms Mochi.Machine.Mread.put_number_original_fetch_200
#print axioms Mochi.Machine.Mread.put_number_original_fetch_207
#print axioms Mochi.Machine.Mread.put_number_original_fetch_212
#print axioms Mochi.Machine.Mread.put_number_original_fetch_213
#print axioms Mochi.Machine.Mread.put_number_original_fetch_224
#print axioms Mochi.Machine.Mread.put_number_original_fetch_229
#print axioms Mochi.Machine.Mread.put_number_original_fetch_232
#print axioms Mochi.Machine.Mread.put_number_original_fetch_234
#print axioms Mochi.Machine.Mread.put_number_original_fetch_237
#print axioms Mochi.Machine.Mread.put_number_original_fetch_240
#print axioms Mochi.Machine.Mread.put_number_original_fetch_242
#print axioms Mochi.Machine.Mread.put_number_original_fetch_244
#print axioms Mochi.Machine.Mread.put_number_original_fetch_249
#print axioms Mochi.Machine.Mread.put_number_original_fetch_251
#print axioms Mochi.Machine.Mread.put_number_original_fetch_253
#print axioms Mochi.Machine.Mread.put_number_original_fetch_258
#print axioms Mochi.Machine.Mread.put_number_original_fetch_263
#print axioms Mochi.Machine.Mread.put_number_original_fetch_268
