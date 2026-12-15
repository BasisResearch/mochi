import MochiMread.PutSliceZeroWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem put_slice_small_fetch_257 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+257)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119512 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 257 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_257 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+257)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119512 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 257 (by decide) (by rfl)

theorem put_slice_small_fetch_264 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+264)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119537 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 264 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_264 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+264)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119537 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 264 (by decide) (by rfl)

theorem put_slice_small_fetch_271 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+271)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 271 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_271 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+271)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 271 (by decide) (by rfl)

theorem put_slice_small_fetch_278 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+278)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (392))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 278 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+278)+2+Int64.ofInt (112))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_small_scalar_fetch_278 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+278)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (392))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 278 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+278)+2+Int64.ofInt (112))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_small_fetch_280 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+280)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 280 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_280 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+280)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.imm (ConstExpr.int64 65536))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 280 (by decide) (by rfl)

theorem put_slice_small_fetch_285 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+285)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119516 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 285 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_285 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+285)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.r10) (Width.W64))
      { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119516 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 285 (by decide) (by rfl)

theorem put_slice_small_fetch_292 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+292)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 292 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_292 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+292)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 292 (by decide) (by rfl)

theorem put_slice_small_fetch_295 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+295)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 295 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_295 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+295)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 295 (by decide) (by rfl)

theorem put_slice_small_fetch_298 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+298)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmovcc (CondCode.a) (Reg.low (Reg64.rcx) (Width.W64)) (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 298 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_298 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+298)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmovcc (CondCode.a) (Reg.low (Reg64.rcx) (Width.W64)) (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 298 (by decide) (by rfl)

theorem put_slice_small_fetch_302 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+302)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 2))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 302 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_302 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+302)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 2))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 302 (by decide) (by rfl)

theorem put_slice_small_fetch_304 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+304)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 304 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_304 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+304)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 304 (by decide) (by rfl)

theorem put_slice_small_fetch_306 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+306)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rdi) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.r10)),
        idx := some { reg := Reg64.rdx, scale := Width.W8 },
        disp := ConstExpr.int64 0 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 306 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_306 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+306)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rdi) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.r10)),
        idx := some { reg := Reg64.rdx, scale := Width.W8 },
        disp := ConstExpr.int64 0 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 306 (by decide) (by rfl)

theorem put_slice_small_fetch_310 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+310)=some ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 10))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 310 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_310 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+310)=some ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 10))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 310 (by decide) (by rfl)

theorem put_slice_small_fetch_320 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+320)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r8)),
          idx := some { reg := Reg64.rax, scale := Width.W8 },
          disp := ConstExpr.int64 0 })))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 320 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_320 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+320)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.movzx (w' := .W8)
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32)))
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.r8)),
          idx := some { reg := Reg64.rax, scale := Width.W8 },
          disp := ConstExpr.int64 0 })))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 320 (by decide) (by rfl)

theorem put_slice_small_fetch_325 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+325)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.rdi)),
          idx := some { reg := Reg64.rax, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 325 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_325 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+325)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W8)
    (Operation.mov
      (RegOrMem.mem
        { base := some (RegOrRip.reg (Reg64.rdi)),
          idx := some { reg := Reg64.rax, scale := Width.W8 },
          disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W8))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 325 (by decide) (by rfl)

theorem put_slice_small_fetch_329 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+329)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 329 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_329 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+329)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 329 (by decide) (by rfl)

theorem put_slice_small_fetch_333 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+333)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 333 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_333 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+333)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 333 (by decide) (by rfl)

theorem put_slice_small_fetch_336 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+336)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (320))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 336 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+336)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_small_scalar_fetch_336 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+336)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (320))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 336 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+336)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_small_fetch_338 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+338)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 338 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_338 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+338)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.add
      (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 338 (by decide) (by rfl)

theorem put_slice_small_fetch_341 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+341)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119428 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 341 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_341 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+341)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119428 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 341 (by decide) (by rfl)

theorem put_slice_small_fetch_348 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+348)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 348 (by decide) (by rfl)

theorem put_slice_small_scalar_fetch_348 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+348)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub
      (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 348 (by decide) (by rfl)

theorem put_slice_small_fetch_351 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+351)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (631))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 351 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+351)+6+Int64.ofInt (274))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_small_scalar_fetch_351 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+351)=some ⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (631))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 351 (by decide)
  change some (⟨6,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+351)+6+Int64.ofInt (274))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

end Mochi.Machine.Mread
