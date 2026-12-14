import MochiMread.ReaderCellComplete
import MochiMread.ParseCode
import MochiMmap.ByteReturn
import MochiMmap.StoreWord
import MochiMmap.Fragments
import MochiMmap.InitAddress

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

def readerLineBytes : List UInt8 := [
  0x48, 0x89, 0xf9, 0x49, 0x89, 0xf0, 0x48, 0x85, 0xff, 0x75, 0x35, 0x48, 0xc7, 0x6, 0x0, 0x0,
  0x0, 0x0, 0xbe, 0x10, 0x0, 0x0, 0x0, 0x48, 0x8b, 0x5, 0xea, 0x47, 0x20, 0x0, 0x48, 0x83,
  0xf8, 0x7, 0x76, 0x48, 0x48, 0x83, 0xe8, 0x8, 0x48, 0x39, 0xf0, 0x72, 0x3f, 0x48, 0x8b, 0x3d,
  0xcc, 0x47, 0x20, 0x0, 0xe8, 0x27, 0xf9, 0xff, 0xff, 0xeb, 0x33, 0xf, 0x1f, 0x44, 0x0, 0x0,
  0x48, 0x8d, 0x7c, 0xbf, 0xfb, 0x31, 0xc0, 0x48, 0xbe, 0xfd, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0x1f, 0x48, 0x39, 0xfe, 0x73, 0x2a, 0x49, 0x89, 0x0, 0x48, 0x8d, 0x4, 0x89, 0x48, 0xb9, 0xfd,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x1f, 0x48, 0x39, 0xc1, 0x73, 0x44, 0x31, 0xc0, 0x48, 0x89,
  0x2, 0x49, 0x3b, 0x0, 0x72, 0x47, 0xc3, 0x66, 0xf, 0x1f, 0x84, 0x0, 0x0, 0x0, 0x0, 0x0,
  0x48, 0x8b, 0x35, 0x81, 0x47, 0x20, 0x0, 0x48, 0x83, 0xfe, 0x7, 0x76, 0xc9, 0x48, 0x8d, 0x3c,
  0xfd, 0x10, 0x0, 0x0, 0x0, 0x48, 0x83, 0xee, 0x8, 0x48, 0x39, 0xfe, 0x72, 0xb8, 0x48, 0x89,
  0xfe, 0x48, 0x8b, 0x3d, 0x58, 0x47, 0x20, 0x0, 0xe8, 0xb3, 0xf8, 0xff, 0xff, 0xeb, 0xa7, 0x90,
  0x48, 0x8d, 0x34, 0xc5, 0x10, 0x0, 0x0, 0x0, 0xe9, 0x5a, 0xff, 0xff, 0xff, 0xe8, 0xbe, 0xfb,
  0xff, 0xff]

theorem reader_line_instruction_count :
    (scanParser 194 0 readerLineBytes).map List.length=some 47 := by rfl

theorem reader_line_fetch_0 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem base=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  change fetchWith decodeFillScalar mem base=_
  simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem reader_line_fetch_3 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+3)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 3 (by decide) (by rfl)

theorem reader_line_fetch_6 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+6)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.test
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 6 (by decide) (by rfl)

theorem reader_line_fetch_9 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+9)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nz)) (base+64)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 9 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.nz)) ((base+9)+2+Int64.ofInt (53))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_line_fetch_11 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+11)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := none, disp := ConstExpr.int64 0 })
      (Operand.imm (ConstExpr.int64 0))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 11 (by decide) (by rfl)

theorem reader_line_fetch_18 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+18)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.imm (ConstExpr.int64 16))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 18 (by decide) (by rfl)

theorem reader_line_fetch_23 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+23)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2115562 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 23 (by decide) (by rfl)

theorem reader_line_fetch_30 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+30)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 7))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 30 (by decide) (by rfl)

theorem reader_line_fetch_34 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+34)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) (base+108)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 34 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.be)) ((base+34)+2+Int64.ofInt (72))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_line_fetch_36 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+36)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 8))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 36 (by decide) (by rfl)

theorem reader_line_fetch_40 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+40)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 40 (by decide) (by rfl)

theorem reader_line_fetch_43 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+43)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+108)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 43 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.c)) ((base+43)+2+Int64.ofInt (63))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_line_fetch_45 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+45)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2115532 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 45 (by decide) (by rfl)

theorem reader_line_fetch_52 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+52)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-1753)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 52 (by decide) (by rfl)

theorem reader_line_fetch_57 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+57)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+110)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 57 (by decide)
  change some (⟨2,Kind.branch none ((base+57)+2+Int64.ofInt (51))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_line_fetch_59 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+59)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 5))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 59 (by decide) (by rfl)

theorem reader_line_fetch_64 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+64)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rdi) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rdi)),
        idx := some { reg := Reg64.rdi, scale := Width.W32 },
        disp := ConstExpr.int64 (-5) }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 64 (by decide) (by rfl)

theorem reader_line_fetch_69 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+69)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 69 (by decide) (by rfl)

theorem reader_line_fetch_71 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+71)=some ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.imm (ConstExpr.int64 2305843009213693949))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 71 (by decide) (by rfl)

theorem reader_line_fetch_81 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+81)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 81 (by decide) (by rfl)

theorem reader_line_fetch_84 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+84)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nc)) (base+128)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 84 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.nc)) ((base+84)+2+Int64.ofInt (42))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_line_fetch_86 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+86)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 86 (by decide) (by rfl)

theorem reader_line_fetch_89 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+89)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rax) (Width.W64))
      { base := some (RegOrRip.reg (Reg64.rcx)),
        idx := some { reg := Reg64.rcx, scale := Width.W32 },
        disp := ConstExpr.int64 0 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 89 (by decide) (by rfl)

theorem reader_line_fetch_93 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+93)=some ⟨10,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.imm (ConstExpr.int64 2305843009213693949))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 93 (by decide) (by rfl)

theorem reader_line_fetch_103 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+103)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 103 (by decide) (by rfl)

theorem reader_line_fetch_106 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+106)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.nc)) (base+176)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 106 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.nc)) ((base+106)+2+Int64.ofInt (68))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_line_fetch_108 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+108)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W32)
    (Operation.xor
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 108 (by decide) (by rfl)

theorem reader_line_fetch_110 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+110)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 })
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 110 (by decide) (by rfl)

theorem reader_line_fetch_113 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+113)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))
      (Operand.regOrMem
        (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 0 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 113 (by decide) (by rfl)

theorem reader_line_fetch_116 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+116)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+189)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 116 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.c)) ((base+116)+2+Int64.ofInt (71))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_line_fetch_118 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+118)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W64) (Operation.ret))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 118 (by decide) (by rfl)

theorem reader_line_fetch_119 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+119)=some ⟨9,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W16) (Operation.nop 9))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 119 (by decide) (by rfl)

theorem reader_line_fetch_128 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+128)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2115457 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 128 (by decide) (by rfl)

theorem reader_line_fetch_135 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+135)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.imm (ConstExpr.int64 7))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 135 (by decide) (by rfl)

theorem reader_line_fetch_139 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+139)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.be)) (base+86)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 139 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.be)) ((base+139)+2+Int64.ofInt (-55))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_line_fetch_141 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+141)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rdi) (Width.W64))
      { base := none, idx := some { reg := Reg64.rdi, scale := Width.W64 }, disp := ConstExpr.int64 16 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 141 (by decide) (by rfl)

theorem reader_line_fetch_149 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+149)=some ⟨4,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.imm (ConstExpr.int64 8))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 149 (by decide) (by rfl)

theorem reader_line_fetch_153 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+153)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.cmp
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 153 (by decide) (by rfl)

theorem reader_line_fetch_156 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+156)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch (some (CondCode.c)) (base+86)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 156 (by decide)
  change some (⟨2,Kind.branch (some (CondCode.c)) ((base+156)+2+Int64.ofInt (-72))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_line_fetch_158 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+158)=some ⟨3,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 158 (by decide) (by rfl)

theorem reader_line_fetch_161 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+161)=some ⟨7,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.mov
      (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))
      (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.rip), idx := none, disp := ConstExpr.int64 2115416 }))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 161 (by decide) (by rfl)

theorem reader_line_fetch_168 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+168)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-1869)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 168 (by decide) (by rfl)

theorem reader_line_fetch_173 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+173)=some ⟨2,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+86)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 173 (by decide)
  change some (⟨2,Kind.branch none ((base+173)+2+Int64.ofInt (-89))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_line_fetch_175 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+175)=some ⟨1,Mochi.Machine.Mmap.Encoding.Kind.instruction (Instr.regular (Width.W64) (Width.W32) (Operation.nop 1))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 175 (by decide) (by rfl)

theorem reader_line_fetch_176 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+176)=some ⟨8,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular
    (Width.W64)
    (Width.W64)
    (Operation.lea
      (Reg.low (Reg64.rsi) (Width.W64))
      { base := none, idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 16 }))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 176 (by decide) (by rfl)

theorem reader_line_fetch_184 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+184)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.branch none (base+23)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 184 (by decide)
  change some (⟨5,Kind.branch none ((base+184)+5+Int64.ofInt (-166))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_line_fetch_189 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerLineBytes) :
    fetchFillScalar mem (base+189)=some ⟨5,Mochi.Machine.Mmap.Encoding.Kind.instruction
  (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-1090)))))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 189 (by decide) (by rfl)

end Mochi.Machine.Mread
