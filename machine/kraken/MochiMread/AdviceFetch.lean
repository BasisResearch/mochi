import MochiMread.AdviceWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem put_slice_advice_fetch_153 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+153)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 153 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_153 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+153)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 153 (by decide) (by rfl)

theorem put_slice_advice_fetch_156 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+156)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119396 }) (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 156 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_156 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+156)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119396 }) (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 156 (by decide) (by rfl)

theorem put_slice_advice_fetch_164 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+164)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119413 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 164 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_164 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+164)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119413 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 164 (by decide) (by rfl)

theorem put_slice_advice_fetch_171 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+171)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 4))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 171 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_171 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+171)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 4))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 171 (by decide) (by rfl)

theorem put_slice_advice_fetch_176 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+176)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (224))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 176 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+176)+2+Int64.ofInt (46))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_advice_scalar_fetch_176 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+176)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (224))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 176 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+176)+2+Int64.ofInt (46))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_advice_fetch_178 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+178)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 3))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 178 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_178 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+178)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 3))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 178 (by decide) (by rfl)

theorem put_slice_advice_fetch_181 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+181)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 181 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_181 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+181)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 11))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 181 (by decide) (by rfl)

theorem put_slice_advice_fetch_192 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+192)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some ⟨Reg64.r10,Width.W64⟩, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 192 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_192 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+192)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some ⟨Reg64.r10,Width.W64⟩, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 192 (by decide) (by rfl)

theorem put_slice_advice_fetch_197 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+197)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 197 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_197 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+197)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 197 (by decide) (by rfl)

theorem put_slice_advice_fetch_200 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+200)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 8 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 200 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_200 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+200)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 8 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 200 (by decide) (by rfl)

theorem put_slice_advice_fetch_204 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+204)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 28))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 204 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_204 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+204)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 28))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 204 (by decide) (by rfl)

theorem put_slice_advice_syscall_fetch_209 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    Syscall.fetch mem (base+209)=true := by
  apply Syscall.fetch_exact mem (base+209)
  · simpa only [Int64.toBitVec_add,show (209 : Int64).toBitVec=209#64 by rfl,show readerPutSliceBytes[209]! =0x0f by rfl] using code 209 (by decide)
  · have selected := code 210 (by decide)
    simpa only [Int64.toBitVec_add,show (209 : Int64).toBitVec=209#64 by rfl,
      show BitVec.ofNat 64 210=209#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerPutSliceBytes[210]! =0x05 by rfl] using selected

theorem put_slice_advice_fetch_211 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+211)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 211 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_211 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+211)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 211 (by decide) (by rfl)

theorem put_slice_advice_fetch_215 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+215)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119338 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 215 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_215 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+215)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119338 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 215 (by decide) (by rfl)

theorem put_slice_advice_fetch_222 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+222)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (192))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 222 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+222)+2+Int64.ofInt (-32))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_advice_scalar_fetch_222 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+222)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+Int64.ofInt (192))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 222 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) ((base+222)+2+Int64.ofInt (-32))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_advice_fetch_224 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+224)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119317 }) (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 224 (by decide) (by rfl)

theorem put_slice_advice_scalar_fetch_224 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+224)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119317 }) (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 224 (by decide) (by rfl)

end Mochi.Machine.Mread
