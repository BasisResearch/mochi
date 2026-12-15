import MochiMread.PutSliceDamageSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem put_slice_zero_fetch_30 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+30)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r8) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdi)),
        idx := some { reg := Reg64.rdx, scale := Width.W8 },
        disp := ConstExpr.int64 0 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 30 (by decide) (by rfl)

theorem put_slice_zero_fetch_34 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+34)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 262143))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 34 (by decide) (by rfl)

theorem put_slice_zero_fetch_41 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+41)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) (base+Int64.ofInt (128))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 41 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) ((base+41)+2+Int64.ofInt (85))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_zero_fetch_128 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+128)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119417 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 128 (by decide) (by rfl)

theorem put_slice_zero_fetch_135 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+135)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 135 (by decide) (by rfl)

theorem put_slice_zero_fetch_138 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+138)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119407 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 138 (by decide) (by rfl)

theorem put_slice_zero_fetch_145 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+145)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 262143))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 145 (by decide) (by rfl)

theorem put_slice_zero_fetch_151 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+151)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) (base+Int64.ofInt (235))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 151 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) ((base+151)+2+Int64.ofInt (82))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_zero_fetch_235 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+235)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.imm (ConstExpr.int64 32767))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 235 (by decide) (by rfl)

theorem put_slice_zero_fetch_242 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+242)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) (base+Int64.ofInt (664))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 242 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) ((base+242)+6+Int64.ofInt (416))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_zero_fetch_248 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+248)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 248 (by decide) (by rfl)

theorem put_slice_zero_fetch_251 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+251)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (631))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 251 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+251)+6+Int64.ofInt (374))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_zero_fetch_631 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+631)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 631 (by decide) (by rfl)

theorem put_slice_zero_fetch_632 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+632)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 632 (by decide) (by rfl)

theorem put_slice_zero_fetch_633 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+633)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 633 (by decide) (by rfl)

theorem put_slice_zero_fetch_635 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+635)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 635 (by decide) (by rfl)

theorem put_slice_zero_fetch_637 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+637)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 637 (by decide) (by rfl)

theorem put_slice_zero_scalar_fetch_30 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+30)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r8) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdi)),
        idx := some { reg := Reg64.rdx, scale := Width.W8 },
        disp := ConstExpr.int64 0 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 30 (by decide) (by rfl)

theorem put_slice_zero_scalar_fetch_34 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+34)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 262143))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 34 (by decide) (by rfl)

theorem put_slice_zero_scalar_fetch_41 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+41)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) (base+Int64.ofInt (128))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 41 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) ((base+41)+2+Int64.ofInt (85))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_zero_scalar_fetch_128 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+128)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119417 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 128 (by decide) (by rfl)

theorem put_slice_zero_scalar_fetch_135 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+135)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 135 (by decide) (by rfl)

theorem put_slice_zero_scalar_fetch_138 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+138)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119407 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 138 (by decide) (by rfl)

theorem put_slice_zero_scalar_fetch_145 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+145)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 262143))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 145 (by decide) (by rfl)

theorem put_slice_zero_scalar_fetch_151 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+151)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) (base+Int64.ofInt (235))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 151 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) ((base+151)+2+Int64.ofInt (82))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_zero_scalar_fetch_235 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+235)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.imm (ConstExpr.int64 32767))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 235 (by decide) (by rfl)

theorem put_slice_zero_scalar_fetch_242 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+242)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) (base+Int64.ofInt (664))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 242 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.a)) ((base+242)+6+Int64.ofInt (416))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_zero_scalar_fetch_248 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+248)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 248 (by decide) (by rfl)

theorem put_slice_zero_scalar_fetch_251 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+251)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (631))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 251 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+251)+6+Int64.ofInt (374))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_zero_scalar_fetch_637 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+637)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 637 (by decide) (by rfl)

end Mochi.Machine.Mread
