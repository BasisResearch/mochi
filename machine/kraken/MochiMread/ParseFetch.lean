import MochiMread.ParseCode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returnsWith

theorem parser_fetch_multiply {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+50)=some ⟨3,regular .W64 (.mul (reg .r8 .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 50 (by decide) (by rfl)

theorem parser_fetch_quotient_shift {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+53)=some ⟨4,regular .W64 (.shr (reg .rdx .W64) (.imm8 (.int64 3)))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 53 (by decide) (by rfl)

theorem parser_fetch_at_0 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem base=some ⟨3,regular .W32 (.movzx (w' := .W8) (reg .rax .W32) (.mem (memory .rdi 0)))⟩ := by
  change fetchWith decodeParserScalar mem base=_
  simpa only [show (Int64.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at decodeParserScalar code 0 (by decide) (by rfl)

theorem parser_fetch_at_3 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+3)=some ⟨3,regular .W64 (.mov (reg .r9 .W64) (operand .rsi .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 3 (by decide) (by rfl)

theorem parser_fetch_at_6 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+6)=some ⟨2,regular .W32 (.xor (reg .rsi .W32) (operand .rsi .W32))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 6 (by decide) (by rfl)

theorem parser_fetch_at_8 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+8)=some ⟨2,regular .W8 (.test (reg .rax .W8) (operand .rax .W8))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 8 (by decide) (by rfl)

theorem parser_fetch_at_12 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+12)=some ⟨10,regular .W64 (.mov (reg .r8 .W64) (.imm (.int64 (Int64.ofInt (-3689348814741910323)))))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 12 (by decide) (by rfl)

theorem parser_fetch_at_24 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+24)=some ⟨8,regular .W32 (.nop 8)⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 24 (by decide) (by rfl)

theorem parser_fetch_at_32 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+32)=some ⟨3,regular .W32 (.movsx (w' := .W8) (reg .rcx .W32) (reg .rax .W8))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 32 (by decide) (by rfl)

theorem parser_fetch_at_35 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+35)=some ⟨3,regular .W32 (.sub (reg .rcx .W32) (immediate 48))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 35 (by decide) (by rfl)

theorem parser_fetch_at_38 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+38)=some ⟨3,regular .W64 (.movsx (w' := .W32) (reg .rcx .W64) (reg .rcx .W32))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 38 (by decide) (by rfl)

theorem parser_fetch_at_41 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+41)=some ⟨3,regular .W64 (.mov (reg .rdx .W64) (operand .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 41 (by decide) (by rfl)

theorem parser_fetch_at_44 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+44)=some ⟨3,regular .W64 (.not (reg .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 44 (by decide) (by rfl)

theorem parser_fetch_at_47 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+47)=some ⟨3,regular .W64 (.mov (reg .rax .W64) (operand .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 47 (by decide) (by rfl)

theorem parser_fetch_at_57 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+57)=some ⟨3,regular .W64 (.cmp (reg .rdx .W64) (operand .rsi .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 57 (by decide) (by rfl)

theorem parser_fetch_at_62 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+62)=some ⟨4,regular .W64 (.lea (.low .rax .W64) {base := some (.reg .rsi),idx := some ⟨.rsi,.W32⟩,disp := .int64 0})⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 62 (by decide) (by rfl)

theorem parser_fetch_at_66 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+66)=some ⟨4,regular .W64 (.add (reg .rdi .W64) (immediate 1))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 66 (by decide) (by rfl)

theorem parser_fetch_at_70 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+70)=some ⟨4,regular .W64 (.lea (.low .rsi .W64) {base := some (.reg .rcx),idx := some ⟨.rax,.W16⟩,disp := .int64 0})⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 70 (by decide) (by rfl)

theorem parser_fetch_at_74 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+74)=some ⟨3,regular .W32 (.movzx (w' := .W8) (reg .rax .W32) (.mem (memory .rdi 0)))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 74 (by decide) (by rfl)

theorem parser_fetch_at_77 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+77)=some ⟨2,regular .W8 (.test (reg .rax .W8) (operand .rax .W8))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 77 (by decide) (by rfl)

theorem parser_fetch_at_81 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+81)=some ⟨3,regular .W32 (.lea (.low .rdx .W32) (memory .rax (-48)))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 81 (by decide) (by rfl)

theorem parser_fetch_at_84 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+84)=some ⟨3,regular .W8 (.cmp (reg .rdx .W8) (immediate 9))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 84 (by decide) (by rfl)

theorem parser_fetch_at_89 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+89)=some ⟨2,regular .W32 (.xor (reg .rax .W32) (operand .rax .W32))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 89 (by decide) (by rfl)

theorem parser_fetch_at_91 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+91)=some ⟨1,regular .W64 .ret⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 91 (by decide) (by rfl)

theorem parser_fetch_at_92 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+92)=some ⟨3,regular .W64 (.mov (.mem (memory .r9 0)) (operand .rsi .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 92 (by decide) (by rfl)

theorem parser_fetch_at_95 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+95)=some ⟨5,regular .W32 (.mov (reg .rax .W32) (immediate 1))⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 95 (by decide) (by rfl)

theorem parser_fetch_at_100 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+100)=some ⟨1,regular .W64 .ret⟩ := by
  exact fetchWith_of_loaded_at decodeParserScalar code 100 (by decide) (by rfl)

theorem parser_fetch_at_10 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+10)=some ⟨2,.branch (some .z) (base+92)⟩ := by
  apply fetchWith_of_loaded_at decodeParserScalar code 10 (by decide)
  change some (⟨2,Kind.branch (some .z) ((base+10)+2+Int64.ofInt (80))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem parser_fetch_at_22 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+22)=some ⟨2,.branch (none) (base+81)⟩ := by
  apply fetchWith_of_loaded_at decodeParserScalar code 22 (by decide)
  change some (⟨2,Kind.branch (none) ((base+22)+2+Int64.ofInt (57))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem parser_fetch_at_60 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+60)=some ⟨2,.branch (some .c) (base+89)⟩ := by
  apply fetchWith_of_loaded_at decodeParserScalar code 60 (by decide)
  change some (⟨2,Kind.branch (some .c) ((base+60)+2+Int64.ofInt (27))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem parser_fetch_at_79 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+79)=some ⟨2,.branch (some .z) (base+92)⟩ := by
  apply fetchWith_of_loaded_at decodeParserScalar code 79 (by decide)
  change some (⟨2,Kind.branch (some .z) ((base+79)+2+Int64.ofInt (11))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem parser_fetch_at_87 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerParseBytes) :
    fetchParserScalar mem (base+87)=some ⟨2,.branch (some .be) (base+32)⟩ := by
  apply fetchWith_of_loaded_at decodeParserScalar code 87 (by decide)
  change some (⟨2,Kind.branch (some .be) ((base+87)+2+Int64.ofInt (-57))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

end Mochi.Machine.Mread
