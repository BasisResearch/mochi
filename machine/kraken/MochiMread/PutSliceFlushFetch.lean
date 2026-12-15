import MochiMread.PutSliceSmallSpec

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem put_slice_flush_fetch_357 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+357)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 357 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_357 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+357)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 357 (by decide) (by rfl)

theorem put_slice_flush_fetch_360 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+360)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 360 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_360 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+360)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 360 (by decide) (by rfl)

theorem put_slice_flush_fetch_367 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+367)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (392))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 367 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+367)+2+Int64.ofInt (23))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_scalar_fetch_367 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+367)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (392))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 367 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+367)+2+Int64.ofInt (23))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_fetch_369 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+369)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 369 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_369 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+369)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 369 (by decide) (by rfl)

theorem put_slice_flush_fetch_374 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+374)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 374 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_374 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+374)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 374 (by decide) (by rfl)

theorem put_slice_flush_fetch_377 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+377)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 377 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_377 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+377)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 377 (by decide) (by rfl)

theorem put_slice_flush_fetch_380 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+380)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmovcc (CondCode.a) (Reg.low (Reg64.rcx) (Width.W64)) (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 380 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_380 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+380)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmovcc (CondCode.a) (Reg.low (Reg64.rcx) (Width.W64)) (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 380 (by decide) (by rfl)

theorem put_slice_flush_fetch_384 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+384)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (304))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 384 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+384)+2+Int64.ofInt (-82))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_scalar_fetch_384 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+384)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (304))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 384 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+384)+2+Int64.ofInt (-82))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_fetch_392 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+392)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119409 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 392 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_392 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+392)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119409 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 392 (by decide) (by rfl)

theorem put_slice_flush_fetch_399 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+399)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 399 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_399 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+399)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 399 (by decide) (by rfl)

theorem put_slice_flush_fetch_404 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+404)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 404 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_404 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+404)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 404 (by decide) (by rfl)

theorem put_slice_flush_fetch_409 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+409)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 7))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 409 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_409 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+409)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 7))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 409 (by decide) (by rfl)

theorem put_slice_flush_fetch_416 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+416)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 416 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_416 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+416)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 416 (by decide) (by rfl)

theorem put_slice_flush_fetch_421 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+421)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 421 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_421 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+421)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 421 (by decide) (by rfl)

theorem put_slice_flush_fetch_424 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+424)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) (base+Int64.ofInt (736))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 424 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) ((base+424)+6+Int64.ofInt (306))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_scalar_fetch_424 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+424)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) (base+Int64.ofInt (736))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 424 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) ((base+424)+6+Int64.ofInt (306))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_fetch_430 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+430)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 430 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_430 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+430)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 430 (by decide) (by rfl)

theorem put_slice_flush_fetch_433 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+433)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 433 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_433 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+433)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 433 (by decide) (by rfl)

theorem put_slice_flush_fetch_436 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+436)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (416))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 436 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+436)+2+Int64.ofInt (-22))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_scalar_fetch_436 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+436)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (416))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 436 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+436)+2+Int64.ofInt (-22))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_fetch_438 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+438)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 438 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_438 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+438)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 438 (by decide) (by rfl)

theorem put_slice_flush_fetch_443 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+443)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 443 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_443 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+443)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 443 (by decide) (by rfl)

theorem put_slice_flush_fetch_446 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+446)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmovcc (CondCode.be) (Reg.low (Reg64.rcx) (Width.W64)) (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 446 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_446 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+446)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmovcc (CondCode.be) (Reg.low (Reg64.rcx) (Width.W64)) (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 446 (by decide) (by rfl)

theorem put_slice_flush_fetch_450 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+450)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (304))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 450 (by decide)
  change some (⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+450)+5+Int64.ofInt (-151))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_scalar_fetch_450 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+450)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (304))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 450 (by decide)
  change some (⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+450)+5+Int64.ofInt (-151))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_fetch_736 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+736)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 736 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_736 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+736)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 736 (by decide) (by rfl)

theorem put_slice_flush_fetch_738 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+738)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 738 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_738 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+738)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 738 (by decide) (by rfl)

theorem put_slice_flush_fetch_743 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+743)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 743 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_743 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+743)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 743 (by decide) (by rfl)

theorem put_slice_flush_fetch_748 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+748)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 748 (by decide) (by rfl)

theorem put_slice_flush_scalar_fetch_748 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+748)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 748 (by decide) (by rfl)

theorem put_slice_flush_fetch_753 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+753)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (753))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 753 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+753)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_scalar_fetch_753 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+753)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (753))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 753 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+753)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_flush_syscall_fetch_419 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    Syscall.fetch mem (base+419)=true := by
  apply Syscall.fetch_exact mem (base+419)
  · simpa only [Int64.toBitVec_add,show (419 : Int64).toBitVec=419#64 by rfl,show readerPutSliceBytes[419]! =0x0f by rfl] using code 419 (by decide)
  · have selected := code 420 (by decide)
    simpa only [Int64.toBitVec_add,show (419 : Int64).toBitVec=419#64 by rfl,
      show BitVec.ofNat 64 420=419#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerPutSliceBytes[420]! =0x05 by rfl] using selected

theorem put_slice_flush_syscall_fetch_751 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    Syscall.fetch mem (base+751)=true := by
  apply Syscall.fetch_exact mem (base+751)
  · simpa only [Int64.toBitVec_add,show (751 : Int64).toBitVec=751#64 by rfl,show readerPutSliceBytes[751]! =0x0f by rfl] using code 751 (by decide)
  · have selected := code 752 (by decide)
    simpa only [Int64.toBitVec_add,show (751 : Int64).toBitVec=751#64 by rfl,
      show BitVec.ofNat 64 752=751#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerPutSliceBytes[752]! =0x05 by rfl] using selected

end Mochi.Machine.Mread
