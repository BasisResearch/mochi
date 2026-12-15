import MochiMread.PutSliceBufferedComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem put_slice_large_fetch_664 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+664)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119105 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 664 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_664 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+664)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119105 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 664 (by decide) (by rfl)

theorem put_slice_large_fetch_671 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+671)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rsi) (Width.W64)) { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119130 }))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 671 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_671 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+671)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rsi) (Width.W64)) { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119130 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 671 (by decide) (by rfl)

theorem put_slice_large_fetch_678 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+678)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 678 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_678 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+678)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 678 (by decide) (by rfl)

theorem put_slice_large_fetch_683 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+683)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 683 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_683 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+683)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 683 (by decide) (by rfl)

theorem put_slice_large_fetch_686 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+686)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (704))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 686 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+686)+2+Int64.ofInt (16))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_scalar_fetch_686 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+686)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (704))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 686 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+686)+2+Int64.ofInt (16))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_fetch_688 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+688)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (760))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 688 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+688)+2+Int64.ofInt (70))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_scalar_fetch_688 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+688)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (760))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 688 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+688)+2+Int64.ofInt (70))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_fetch_696 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+696)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 696 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_696 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+696)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 696 (by decide) (by rfl)

theorem put_slice_large_fetch_699 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+699)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 699 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_699 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+699)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 699 (by decide) (by rfl)

theorem put_slice_large_fetch_702 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+702)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (760))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 702 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+702)+2+Int64.ofInt (56))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_scalar_fetch_702 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+702)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) (base+Int64.ofInt (760))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 702 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.z)) ((base+702)+2+Int64.ofInt (56))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_fetch_704 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+704)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 704 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_704 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+704)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 704 (by decide) (by rfl)

theorem put_slice_large_fetch_707 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    Syscall.fetch mem (base+707)=true := by
  apply Syscall.fetch_exact mem (base+707)
  · simpa only [Int64.toBitVec_add,show (707 : Int64).toBitVec=707#64 by rfl,show readerPutSliceBytes[707]! =0x0f by rfl] using code 707 (by decide)
  · have selected := code 708 (by decide)
    simpa only [Int64.toBitVec_add,show (707 : Int64).toBitVec=707#64 by rfl,
      show BitVec.ofNat 64 708=707#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerPutSliceBytes[708]! =0x05 by rfl] using selected

theorem put_slice_large_fetch_709 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+709)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 709 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_709 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+709)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 709 (by decide) (by rfl)

theorem put_slice_large_fetch_712 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+712)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.g)) (base+Int64.ofInt (696))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 712 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.g)) ((base+712)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_scalar_fetch_712 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+712)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.g)) (base+Int64.ofInt (696))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 712 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.g)) ((base+712)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_fetch_714 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+714)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 714 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_714 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+714)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 714 (by decide) (by rfl)

theorem put_slice_large_fetch_716 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+716)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 716 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_716 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+716)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 716 (by decide) (by rfl)

theorem put_slice_large_fetch_721 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+721)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 721 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_721 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+721)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 721 (by decide) (by rfl)

theorem put_slice_large_fetch_726 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+726)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 726 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_726 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+726)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 726 (by decide) (by rfl)

theorem put_slice_large_fetch_729 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    Syscall.fetch mem (base+729)=true := by
  apply Syscall.fetch_exact mem (base+729)
  · simpa only [Int64.toBitVec_add,show (729 : Int64).toBitVec=729#64 by rfl,show readerPutSliceBytes[729]! =0x0f by rfl] using code 729 (by decide)
  · have selected := code 730 (by decide)
    simpa only [Int64.toBitVec_add,show (729 : Int64).toBitVec=729#64 by rfl,
      show BitVec.ofNat 64 730=729#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerPutSliceBytes[730]! =0x05 by rfl] using selected

theorem put_slice_large_fetch_731 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+731)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (731))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 731 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+731)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_scalar_fetch_731 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+731)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (731))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 731 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+731)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_fetch_760 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+760)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119005 }) (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 760 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_760 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+760)=some ⟨11,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2119005 }) (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 760 (by decide) (by rfl)

theorem put_slice_large_fetch_771 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+771)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 771 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_771 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+771)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 771 (by decide) (by rfl)

theorem put_slice_large_fetch_776 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+776)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 8))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 776 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_776 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+776)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 8))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 776 (by decide) (by rfl)

theorem put_slice_large_fetch_784 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+784)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 784 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_784 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+784)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 784 (by decide) (by rfl)

theorem put_slice_large_fetch_787 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+787)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 787 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_787 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+787)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 787 (by decide) (by rfl)

theorem put_slice_large_fetch_790 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+790)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 790 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_790 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+790)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 790 (by decide) (by rfl)

theorem put_slice_large_fetch_793 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    Syscall.fetch mem (base+793)=true := by
  apply Syscall.fetch_exact mem (base+793)
  · simpa only [Int64.toBitVec_add,show (793 : Int64).toBitVec=793#64 by rfl,show readerPutSliceBytes[793]! =0x0f by rfl] using code 793 (by decide)
  · have selected := code 794 (by decide)
    simpa only [Int64.toBitVec_add,show (793 : Int64).toBitVec=793#64 by rfl,
      show BitVec.ofNat 64 794=793#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerPutSliceBytes[794]! =0x05 by rfl] using selected

theorem put_slice_large_fetch_795 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+795)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 795 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_795 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+795)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 795 (by decide) (by rfl)

theorem put_slice_large_fetch_798 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+798)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) (base+Int64.ofInt (813))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 798 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) ((base+798)+2+Int64.ofInt (13))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_scalar_fetch_798 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+798)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) (base+Int64.ofInt (813))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 798 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.le)) ((base+798)+2+Int64.ofInt (13))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_fetch_800 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+800)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 800 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_800 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+800)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 800 (by decide) (by rfl)

theorem put_slice_large_fetch_803 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+803)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 803 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_803 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+803)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 803 (by decide) (by rfl)

theorem put_slice_large_fetch_806 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+806)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (784))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 806 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+806)+2+Int64.ofInt (-24))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_scalar_fetch_806 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+806)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+Int64.ofInt (784))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 806 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) ((base+806)+2+Int64.ofInt (-24))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_fetch_808 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+808)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (631))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 808 (by decide)
  change some (⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+808)+5+Int64.ofInt (-182))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_scalar_fetch_808 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+808)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (631))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 808 (by decide)
  change some (⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+808)+5+Int64.ofInt (-182))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_fetch_813 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+813)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 813 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_813 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+813)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 813 (by decide) (by rfl)

theorem put_slice_large_fetch_815 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+815)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 815 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_815 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+815)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 231))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 815 (by decide) (by rfl)

theorem put_slice_large_fetch_820 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+820)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 820 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_820 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+820)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W32))) (Operand.imm (ConstExpr.int64 3))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 820 (by decide) (by rfl)

theorem put_slice_large_fetch_825 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+825)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeErrorScalar code 825 (by decide) (by rfl)

theorem put_slice_large_scalar_fetch_825 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+825)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 825 (by decide) (by rfl)

theorem put_slice_large_fetch_828 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    Syscall.fetch mem (base+828)=true := by
  apply Syscall.fetch_exact mem (base+828)
  · simpa only [Int64.toBitVec_add,show (828 : Int64).toBitVec=828#64 by rfl,show readerPutSliceBytes[828]! =0x0f by rfl] using code 828 (by decide)
  · have selected := code 829 (by decide)
    simpa only [Int64.toBitVec_add,show (828 : Int64).toBitVec=828#64 by rfl,
      show BitVec.ofNat 64 829=828#64+1#64 by rfl,show (1 : BitVec 64)=1#64 by rfl,BitVec.add_assoc,
      show readerPutSliceBytes[829]! =0x05 by rfl] using selected

theorem put_slice_large_fetch_830 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchWith decodeErrorScalar mem (base+830)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (830))⟩ := by
  apply fetchWith_of_loaded_at decodeErrorScalar code 830 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+830)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem put_slice_large_scalar_fetch_830 (mem : DataMem) (base : Int64)
    (code : BytesAt mem base.toBitVec readerPutSliceBytes) :
    fetchFillScalar mem (base+830)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+Int64.ofInt (830))⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 830 (by decide)
  change some (⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none ((base+830)+2+Int64.ofInt (-2))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

end Mochi.Machine.Mread
