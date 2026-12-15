import MochiMread.TextLogic

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem text_native_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+0)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 0 (by decide) (by rfl)

theorem text_native_error_fetch_0 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+0)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 0 (by decide) (by rfl)

theorem text_native_fetch_1 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+1)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 1 (by decide) (by rfl)

theorem text_native_error_fetch_1 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+1)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 1 (by decide) (by rfl)

theorem text_native_fetch_2 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+2)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 2 (by decide) (by rfl)

theorem text_native_error_fetch_2 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+2)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 2 (by decide) (by rfl)

theorem text_native_fetch_11 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+11)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (384))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 11 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+11)+6+Int64.ofInt (367))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_11 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+11)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (384))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 11 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+11)+6+Int64.ofInt (367))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_17 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+17)=some ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 137438953471))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 17 (by decide) (by rfl)

theorem text_native_error_fetch_17 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+17)=some ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 137438953471))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 17 (by decide) (by rfl)

theorem text_native_fetch_27 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+27)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 27 (by decide) (by rfl)

theorem text_native_error_fetch_27 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+27)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 27 (by decide) (by rfl)

theorem text_native_fetch_30 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+30)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 37))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 30 (by decide) (by rfl)

theorem text_native_error_fetch_30 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+30)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 37))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 30 (by decide) (by rfl)

theorem text_native_fetch_34 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+34)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.and
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 34 (by decide) (by rfl)

theorem text_native_error_fetch_34 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+34)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.and
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 34 (by decide) (by rfl)

theorem text_native_fetch_37 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+37)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.and (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 33554431))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 37 (by decide) (by rfl)

theorem text_native_error_fetch_37 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+37)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.and (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.imm (ConstExpr.int64 33554431))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 37 (by decide) (by rfl)

theorem text_native_fetch_44 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+44)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 44 (by decide) (by rfl)

theorem text_native_error_fetch_44 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+44)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 44 (by decide) (by rfl)

theorem text_native_fetch_48 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+48)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 48 (by decide) (by rfl)

theorem text_native_error_fetch_48 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+48)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 48 (by decide) (by rfl)

theorem text_native_fetch_53 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+53)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 53 (by decide) (by rfl)

theorem text_native_error_fetch_53 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+53)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 53 (by decide) (by rfl)

theorem text_native_fetch_56 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+56)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.ns)) (base+Int64.ofInt (414))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 56 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.ns)) ((base+56)+6+Int64.ofInt (352))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_56 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+56)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.ns)) (base+Int64.ofInt (414))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 56 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.ns)) ((base+56)+6+Int64.ofInt (352))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_62 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+62)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113811 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 62 (by decide) (by rfl)

theorem text_native_error_fetch_62 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+62)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113811 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 62 (by decide) (by rfl)

theorem text_native_fetch_69 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+69)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 69 (by decide) (by rfl)

theorem text_native_error_fetch_69 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+69)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 69 (by decide) (by rfl)

theorem text_native_fetch_72 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+72)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (442))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 72 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+72)+6+Int64.ofInt (364))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_72 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+72)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (442))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 72 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+72)+6+Int64.ofInt (364))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_78 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+78)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 78 (by decide) (by rfl)

theorem text_native_error_fetch_78 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+78)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 78 (by decide) (by rfl)

theorem text_native_fetch_82 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+82)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 82 (by decide) (by rfl)

theorem text_native_error_fetch_82 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+82)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 82 (by decide) (by rfl)

theorem text_native_fetch_85 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+85)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 85 (by decide) (by rfl)

theorem text_native_error_fetch_85 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+85)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 85 (by decide) (by rfl)

theorem text_native_fetch_88 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+88)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (442))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 88 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+88)+6+Int64.ofInt (348))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_88 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+88)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (442))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 88 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+88)+6+Int64.ofInt (348))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_94 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+94)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117883 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 94 (by decide) (by rfl)

theorem text_native_error_fetch_94 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+94)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117883 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 94 (by decide) (by rfl)

theorem text_native_fetch_101 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+101)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 101 (by decide) (by rfl)

theorem text_native_error_fetch_101 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+101)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 101 (by decide) (by rfl)

theorem text_native_fetch_104 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+104)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117873 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 104 (by decide) (by rfl)

theorem text_native_error_fetch_104 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+104)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117873 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 104 (by decide) (by rfl)

theorem text_native_fetch_111 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+111)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 262143))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 111 (by decide) (by rfl)

theorem text_native_error_fetch_111 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+111)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 262143))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 111 (by decide) (by rfl)

theorem text_native_fetch_117 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+117)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) (base+Int64.ofInt (186))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 117 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) ((base+117)+2+Int64.ofInt (67))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_117 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+117)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) (base+Int64.ofInt (186))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 117 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) ((base+117)+2+Int64.ofInt (67))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_119 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+119)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 119 (by decide) (by rfl)

theorem text_native_error_fetch_119 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+119)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 119 (by decide) (by rfl)

theorem text_native_fetch_122 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+122)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117862 })
      (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 122 (by decide) (by rfl)

theorem text_native_error_fetch_122 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+122)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117862 })
      (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 122 (by decide) (by rfl)

theorem text_native_fetch_130 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+130)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rbx) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117879 }))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 130 (by decide) (by rfl)

theorem text_native_error_fetch_130 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+130)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rbx) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117879 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 130 (by decide) (by rfl)

theorem text_native_fetch_137 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+137)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 4))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 137 (by decide) (by rfl)

theorem text_native_error_fetch_137 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+137)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 4))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 137 (by decide) (by rfl)

theorem text_native_fetch_142 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+142)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (175))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 142 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+142)+2+Int64.ofInt (31))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_142 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+142)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (175))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 142 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+142)+2+Int64.ofInt (31))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_144 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+144)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem
          { base := some (RegOrRip.reg (Reg64.rbx)),
            idx := some { reg := Reg64.r8, scale := Width.W64 },
            disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 144 (by decide) (by rfl)

theorem text_native_error_fetch_144 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+144)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem
          { base := some (RegOrRip.reg (Reg64.rbx)),
            idx := some { reg := Reg64.r8, scale := Width.W64 },
            disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 144 (by decide) (by rfl)

theorem text_native_fetch_148 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+148)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 148 (by decide) (by rfl)

theorem text_native_error_fetch_148 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+148)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 148 (by decide) (by rfl)

theorem text_native_fetch_151 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+151)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 8 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 151 (by decide) (by rfl)

theorem text_native_error_fetch_151 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+151)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 8 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 151 (by decide) (by rfl)

theorem text_native_fetch_155 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+155)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 28))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 155 (by decide) (by rfl)

theorem text_native_error_fetch_155 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+155)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 28))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 155 (by decide) (by rfl)

theorem text_native_syscall_fetch_160 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    Syscall.fetch mem (base+160)=true := by
  apply Syscall.fetch_exact mem (base+160)
  · simpa only [Int64.toBitVec_add,show (160 : Int64).toBitVec=160#64 by rfl,
      show readerPutTextBytes[160]! =0x0f by rfl] using code 160 (by decide)
  · have selected := code 161 (by decide)
    simpa only [Int64.toBitVec_add,show (160 : Int64).toBitVec=160#64 by rfl,
      show BitVec.ofNat 64 161=160#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerPutTextBytes[161]! =0x05 by rfl] using selected

theorem text_native_fetch_162 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+162)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 162 (by decide) (by rfl)

theorem text_native_error_fetch_162 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+162)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 162 (by decide) (by rfl)

theorem text_native_fetch_166 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+166)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117819 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 166 (by decide) (by rfl)

theorem text_native_error_fetch_166 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+166)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117819 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 166 (by decide) (by rfl)

theorem text_native_fetch_173 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+173)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (144))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 173 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+173)+2+Int64.ofInt (-31))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_173 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+173)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (144))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 173 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+173)+2+Int64.ofInt (-31))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_175 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+175)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117798 })
      (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 175 (by decide) (by rfl)

theorem text_native_error_fetch_175 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+175)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117798 })
      (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 175 (by decide) (by rfl)

theorem text_native_fetch_186 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+186)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113679 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 186 (by decide) (by rfl)

theorem text_native_error_fetch_186 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+186)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113679 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 186 (by decide) (by rfl)

theorem text_native_fetch_193 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+193)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2118040 }))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 193 (by decide) (by rfl)

theorem text_native_error_fetch_193 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+193)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2118040 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 193 (by decide) (by rfl)

theorem text_native_fetch_200 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+200)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 200 (by decide) (by rfl)

theorem text_native_error_fetch_200 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+200)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 200 (by decide) (by rfl)

theorem text_native_fetch_205 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+205)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 205 (by decide) (by rfl)

theorem text_native_error_fetch_205 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+205)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 205 (by decide) (by rfl)

theorem text_native_fetch_208 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+208)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 208 (by decide) (by rfl)

theorem text_native_error_fetch_208 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+208)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 208 (by decide) (by rfl)

theorem text_native_fetch_211 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+211)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 211 (by decide) (by rfl)

theorem text_native_error_fetch_211 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+211)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 211 (by decide) (by rfl)

theorem text_native_fetch_214 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+214)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nc)) (base+Int64.ofInt (267))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 214 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nc)) ((base+214)+2+Int64.ofInt (51))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_214 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+214)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nc)) (base+Int64.ofInt (267))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 214 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nc)) ((base+214)+2+Int64.ofInt (51))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_216 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+216)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117985 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 216 (by decide) (by rfl)

theorem text_native_error_fetch_216 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+216)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117985 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 216 (by decide) (by rfl)

theorem text_native_fetch_223 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+223)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rax) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 2 }))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 223 (by decide) (by rfl)

theorem text_native_error_fetch_223 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+223)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rax) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 2 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 223 (by decide) (by rfl)

theorem text_native_fetch_227 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+227)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rcx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 1 }))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 227 (by decide) (by rfl)

theorem text_native_error_fetch_227 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+227)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rcx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 1 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 227 (by decide) (by rfl)

theorem text_native_fetch_231 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+231)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 231 (by decide) (by rfl)

theorem text_native_error_fetch_231 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+231)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 231 (by decide) (by rfl)

theorem text_native_fetch_237 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+237)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) (base+Int64.ofInt (320))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 237 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) ((base+237)+2+Int64.ofInt (81))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_237 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+237)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) (base+Int64.ofInt (320))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 237 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) ((base+237)+2+Int64.ofInt (81))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_239 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+239)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 239 (by decide) (by rfl)

theorem text_native_error_fetch_239 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+239)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 239 (by decide) (by rfl)

theorem text_native_fetch_243 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+243)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 243 (by decide) (by rfl)

theorem text_native_error_fetch_243 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+243)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 243 (by decide) (by rfl)

theorem text_native_fetch_245 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+245)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.s)) (base+Int64.ofInt (280))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 245 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.s)) ((base+245)+2+Int64.ofInt (33))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_245 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+245)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.s)) (base+Int64.ofInt (280))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 245 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.s)) ((base+245)+2+Int64.ofInt (33))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_247 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+247)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117954 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 247 (by decide) (by rfl)

theorem text_native_error_fetch_247 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+247)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117954 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 247 (by decide) (by rfl)

theorem text_native_fetch_254 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+254)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 254 (by decide) (by rfl)

theorem text_native_error_fetch_254 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+254)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 254 (by decide) (by rfl)

theorem text_native_fetch_258 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+258)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 258 (by decide) (by rfl)

theorem text_native_error_fetch_258 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+258)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 258 (by decide) (by rfl)

theorem text_native_fetch_262 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+262)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 262 (by decide) (by rfl)

theorem text_native_error_fetch_262 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+262)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 262 (by decide) (by rfl)

theorem text_native_fetch_265 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+265)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (216))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 265 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+265)+2+Int64.ofInt (-51))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_265 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+265)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (216))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 265 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+265)+2+Int64.ofInt (-51))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_267 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+267)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 267 (by decide) (by rfl)

theorem text_native_error_fetch_267 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+267)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 267 (by decide) (by rfl)

theorem text_native_fetch_271 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+271)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 271 (by decide) (by rfl)

theorem text_native_error_fetch_271 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+271)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 271 (by decide) (by rfl)

theorem text_native_fetch_272 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+272)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 272 (by decide) (by rfl)

theorem text_native_error_fetch_272 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+272)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 272 (by decide) (by rfl)

theorem text_native_fetch_273 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+273)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 273 (by decide) (by rfl)

theorem text_native_error_fetch_273 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+273)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 273 (by decide) (by rfl)

theorem text_native_fetch_274 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+274)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 6))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 274 (by decide) (by rfl)

theorem text_native_error_fetch_274 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+274)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 6))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 274 (by decide) (by rfl)

theorem text_native_fetch_280 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+280)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))) (ShiftCountExpr.imm8 (ConstExpr.int64 6))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 280 (by decide) (by rfl)

theorem text_native_fetch_283 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+283)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.or (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 (-64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 283 (by decide) (by rfl)

theorem text_native_fetch_286 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+286)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 286 (by decide) (by rfl)

theorem text_native_error_fetch_286 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+286)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rdx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 286 (by decide) (by rfl)

theorem text_native_fetch_290 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+290)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 290 (by decide) (by rfl)

theorem text_native_error_fetch_290 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+290)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 290 (by decide) (by rfl)

theorem text_native_fetch_294 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+294)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 2))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 294 (by decide) (by rfl)

theorem text_native_error_fetch_294 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+294)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 2))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 294 (by decide) (by rfl)

theorem text_native_fetch_298 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+298)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117903 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 298 (by decide) (by rfl)

theorem text_native_error_fetch_298 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+298)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117903 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 298 (by decide) (by rfl)

theorem text_native_fetch_305 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+305)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 63))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 305 (by decide) (by rfl)

theorem text_native_error_fetch_305 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+305)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 63))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 305 (by decide) (by rfl)

theorem text_native_fetch_308 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+308)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.or (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 (-128)))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 308 (by decide) (by rfl)

theorem text_native_fetch_311 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+311)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rcx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 311 (by decide) (by rfl)

theorem text_native_error_fetch_311 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+311)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r10)),
          idx := some { reg := Reg64.rcx, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 311 (by decide) (by rfl)

theorem text_native_fetch_315 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+315)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (258))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 315 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+315)+2+Int64.ofInt (-59))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_315 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+315)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (258))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 315 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+315)+2+Int64.ofInt (-59))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_317 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+317)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 3))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 317 (by decide) (by rfl)

theorem text_native_error_fetch_317 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+317)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 3))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 317 (by decide) (by rfl)

theorem text_native_fetch_320 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+320)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117913 }))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 320 (by decide) (by rfl)

theorem text_native_error_fetch_320 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+320)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2117913 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 320 (by decide) (by rfl)

theorem text_native_fetch_327 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+327)=some ⟨9,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 9))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 327 (by decide) (by rfl)

theorem text_native_error_fetch_327 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+327)=some ⟨9,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 9))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 327 (by decide) (by rfl)

theorem text_native_fetch_336 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+336)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 336 (by decide) (by rfl)

theorem text_native_error_fetch_336 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+336)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 336 (by decide) (by rfl)

theorem text_native_syscall_fetch_339 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    Syscall.fetch mem (base+339)=true := by
  apply Syscall.fetch_exact mem (base+339)
  · simpa only [Int64.toBitVec_add,show (339 : Int64).toBitVec=339#64 by rfl,
      show readerPutTextBytes[339]! =0x0f by rfl] using code 339 (by decide)
  · have selected := code 340 (by decide)
    simpa only [Int64.toBitVec_add,show (339 : Int64).toBitVec=339#64 by rfl,
      show BitVec.ofNat 64 340=339#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerPutTextBytes[340]! =0x05 by rfl] using selected

theorem text_native_fetch_341 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+341)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 341 (by decide) (by rfl)

theorem text_native_error_fetch_341 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+341)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 341 (by decide) (by rfl)

theorem text_native_fetch_344 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+344)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) (base+Int64.ofInt (361))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 344 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) ((base+344)+2+Int64.ofInt (15))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_344 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+344)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) (base+Int64.ofInt (361))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 344 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) ((base+344)+2+Int64.ofInt (15))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_346 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+346)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 346 (by decide) (by rfl)

theorem text_native_error_fetch_346 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+346)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 346 (by decide) (by rfl)

theorem text_native_fetch_349 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+349)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 349 (by decide) (by rfl)

theorem text_native_error_fetch_349 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+349)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 349 (by decide) (by rfl)

theorem text_native_fetch_352 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+352)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (336))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 352 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+352)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_352 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+352)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (336))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 352 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+352)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_354 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+354)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 354 (by decide) (by rfl)

theorem text_native_error_fetch_354 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+354)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 354 (by decide) (by rfl)

theorem text_native_fetch_359 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+359)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (239))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 359 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+359)+2+Int64.ofInt (-122))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_359 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+359)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (239))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 359 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+359)+2+Int64.ofInt (-122))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_361 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+361)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 361 (by decide) (by rfl)

theorem text_native_error_fetch_361 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+361)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 361 (by decide) (by rfl)

theorem text_native_fetch_363 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+363)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 363 (by decide) (by rfl)

theorem text_native_error_fetch_363 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+363)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 363 (by decide) (by rfl)

theorem text_native_fetch_368 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+368)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 368 (by decide) (by rfl)

theorem text_native_error_fetch_368 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+368)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 368 (by decide) (by rfl)

theorem text_native_fetch_373 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+373)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 373 (by decide) (by rfl)

theorem text_native_error_fetch_373 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+373)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 373 (by decide) (by rfl)

theorem text_native_syscall_fetch_376 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    Syscall.fetch mem (base+376)=true := by
  apply Syscall.fetch_exact mem (base+376)
  · simpa only [Int64.toBitVec_add,show (376 : Int64).toBitVec=376#64 by rfl,
      show readerPutTextBytes[376]! =0x0f by rfl] using code 376 (by decide)
  · have selected := code 377 (by decide)
    simpa only [Int64.toBitVec_add,show (376 : Int64).toBitVec=376#64 by rfl,
      show BitVec.ofNat 64 377=376#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerPutTextBytes[377]! =0x05 by rfl] using selected

theorem text_native_fetch_378 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+378)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (378))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 378 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+378)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_378 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+378)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (378))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 378 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+378)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_380 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+380)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 4))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 380 (by decide) (by rfl)

theorem text_native_error_fetch_380 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+380)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 4))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 380 (by decide) (by rfl)

theorem text_native_fetch_384 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+384)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rdx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 384 (by decide) (by rfl)

theorem text_native_error_fetch_384 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+384)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rdx) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 384 (by decide) (by rfl)

theorem text_native_fetch_389 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+389)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 389 (by decide) (by rfl)

theorem text_native_error_fetch_389 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+389)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 389 (by decide) (by rfl)

theorem text_native_fetch_392 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+392)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-2365)))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 392 (by decide) (by rfl)

theorem text_native_error_fetch_392 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+392)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-2365)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 392 (by decide) (by rfl)

theorem text_native_fetch_397 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+397)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 397 (by decide) (by rfl)

theorem text_native_error_fetch_397 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+397)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 397 (by decide) (by rfl)

theorem text_native_fetch_402 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+402)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 402 (by decide) (by rfl)

theorem text_native_error_fetch_402 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+402)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 402 (by decide) (by rfl)

theorem text_native_fetch_406 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+406)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 406 (by decide) (by rfl)

theorem text_native_error_fetch_406 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+406)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 406 (by decide) (by rfl)

theorem text_native_fetch_408 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+408)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (62))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 408 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+408)+6+Int64.ofInt (-352))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_408 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+408)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (62))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 408 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+408)+6+Int64.ofInt (-352))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_414 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+414)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113459 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 414 (by decide) (by rfl)

theorem text_native_error_fetch_414 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+414)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113459 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 414 (by decide) (by rfl)

theorem text_native_fetch_421 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+421)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113444 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 421 (by decide) (by rfl)

theorem text_native_error_fetch_421 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+421)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2113444 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 421 (by decide) (by rfl)

theorem text_native_fetch_428 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+428)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 428 (by decide) (by rfl)

theorem text_native_error_fetch_428 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+428)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 428 (by decide) (by rfl)

theorem text_native_fetch_432 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+432)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 432 (by decide) (by rfl)

theorem text_native_error_fetch_432 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+432)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 432 (by decide) (by rfl)

theorem text_native_fetch_435 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+435)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 435 (by decide) (by rfl)

theorem text_native_error_fetch_435 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+435)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 435 (by decide) (by rfl)

theorem text_native_fetch_436 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+436)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 436 (by decide) (by rfl)

theorem text_native_error_fetch_436 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+436)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 436 (by decide) (by rfl)

theorem text_native_fetch_437 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+437)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (-1568))⟩ := by
  apply fetchWith_of_loaded_at decodeTextLogic code 437 (by decide)
  change some (⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+437)+5+Int64.ofInt (-2010))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_error_fetch_437 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+437)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (-1568))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 437 (by decide)
  change some (⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+437)+5+Int64.ofInt (-2010))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem text_native_fetch_442 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeTextLogic mem (base+442)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-3119)))))⟩ := by
  exact fetchWith_of_loaded_at decodeTextLogic code 442 (by decide) (by rfl)

theorem text_native_error_fetch_442 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutTextBytes) :
    fetchWith decodeErrorScalar mem (base+442)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-3119)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 442 (by decide) (by rfl)

end Mochi.Machine.Mread
