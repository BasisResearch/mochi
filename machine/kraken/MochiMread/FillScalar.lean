import MochiMread.FillDecode

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The emitted unary complement retains the pinned NOT instruction effects. -/
def fillUnary (bytes : List UInt8) : Option (Decoded × List UInt8) := do
  let (fields,rest) ← prefixes bytes
  let 0xf7 :: modrm :: operands := rest | none
  if fields.op16 ∨ fields.r ≠ 0 ∨ modrm.toNat / 8 % 8 ≠ 2 then none else do
    let (destination,used,tail) ← rmOperand fields fields.width
      (modrm.toNat / 64) (modrm.toNat % 8) operands
    return (⟨fields.size+2+used,plain fields.width (.not destination)⟩,tail)

def decodeFillScalar (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeE pc bytes with
  | some result => some result
  | none => do
    let (decoded,tail) ← fillUnary bytes
    if 0 < decoded.size ∧ decoded.size ≤ 15 ∧ decoded.size ≤ bytes.length ∧
        bytes.drop decoded.size=tail then some (decoded,tail) else none

theorem decode_fill_scalar_existing {pc : Int64} {bytes tail : List UInt8} {decoded : Decoded}
    (existing : decodeE pc bytes=some (decoded,tail)) :
    decodeFillScalar pc bytes=some (decoded,tail) := by
  simp only [decodeFillScalar,existing]

def fetchFillScalar (mem : DataMem) (pc : Int64) : Option Decoded :=
  fetchWith decodeFillScalar mem pc

def stepFillUsing (lookup : DataMem → Int64 → Option Decoded) (state : MachineState) : Effects :=
  if state.data.dmem.get? state.pc.toBitVec=some 0xc4 ∨
      state.data.dmem.get? state.pc.toBitVec=some 0xc5 then stepFill state
  else stepWith lookup state

theorem step_fill_using_existing : stepFillUsing fetchE=stepFill := by
  funext state
  by_cases hasVex : state.data.dmem.get? state.pc.toBitVec=some 0xc4 ∨
    state.data.dmem.get? state.pc.toBitVec=some 0xc5
  · simp only [stepFillUsing,hasVex,↓reduceIte]
  · simp only [stepFillUsing,stepFill,hasVex,↓reduceIte]

theorem step_fill_using_scalar (lookup : DataMem → Int64 → Option Decoded) (state : MachineState)
    (four : state.data.dmem.get? state.pc.toBitVec ≠ some 0xc4)
    (five : state.data.dmem.get? state.pc.toBitVec ≠ some 0xc5) :
    stepFillUsing lookup state=stepWith lookup state := by
  simp only [stepFillUsing,four,five,or_self,↓reduceIte]

theorem fill_not_decodes : decodeFillScalar 0 [0x48,0xf7,0xd2]=
    some (⟨3,regular .W64 (.not (reg .rdx .W64))⟩,[]) := by rfl

theorem fill_not_reject_reserved : decodeFillScalar 0 [0x4c,0xf7,0xd2]=none := by rfl

theorem reader_memset_scalar_fetch_0 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 0)=some ⟨4,.endbr64⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 0 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_4 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 4)=some ⟨3,regular .W64 (.mov (reg .rcx .W64) (operand .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 4 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_7 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 7)=some ⟨3,regular .W64 (.test (reg .rdx .W64) (operand .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 7 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_16 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 16)=some ⟨4,regular .W64 (.lea (.low .rax .W64) (memory .rdx (-1)))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 16 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_20 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 20)=some ⟨4,regular .W64 (.cmp (reg .rax .W64) (immediate 30))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 20 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_30 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 30)=some ⟨3,regular .W64 (.mov (reg .rax .W64) (operand .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 30 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_37 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 37)=some ⟨3,regular .W64 (.mov (reg .rdx .W64) (operand .rdi .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 37 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_40 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 40)=some ⟨4,regular .W64 (.and (reg .rax .W64) (immediate (-32)))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 40 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_49 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 49)=some ⟨4,regular .W64 (.lea (.low .r8 .W64) (indexed .rdi .rax 0))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 49 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_53 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 53)=some ⟨2,regular .W8 (.test (reg .rax .W8) (immediate 32))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 53 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_57 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 57)=some ⟨4,regular .W64 (.lea (.low .rdx .W64) (memory .rdi 32))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 57 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_65 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 65)=some ⟨3,regular .W64 (.cmp (reg .rdx .W64) (operand .r8 .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 65 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_70 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 70)=some ⟨10,regular .W16 (.nop 10)⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 70 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_84 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 84)=some ⟨4,regular .W64 (.add (reg .rdx .W64) (immediate 64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 84 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_93 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 93)=some ⟨3,regular .W64 (.cmp (reg .rdx .W64) (operand .r8 .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 93 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_98 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 98)=some ⟨3,regular .W64 (.cmp (reg .rcx .W64) (operand .rax .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 98 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_106 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 106)=some ⟨3,regular .W64 (.mov (reg .rdx .W64) (operand .rax .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 106 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_109 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 109)=some ⟨4,regular .W8 (.mov (.mem (indexed .rdi .rax 0)) (operand .rsi .W8))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 109 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_113 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 113)=some ⟨4,regular .W64 (.add (reg .rax .W64) (immediate 1))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 113 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_117 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 117)=some ⟨3,regular .W64 (.not (reg .rdx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 117 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_120 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 120)=some ⟨3,regular .W64 (.add (reg .rdx .W64) (operand .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 120 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_123 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 123)=some ⟨3,regular .W64 (.cmp (reg .rax .W64) (operand .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 123 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_128 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 128)=some ⟨3,regular .W32 (.and (reg .rdx .W32) (immediate 1))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 128 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_133 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 133)=some ⟨4,regular .W8 (.mov (.mem (indexed .rdi .rax 0)) (operand .rsi .W8))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 133 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_137 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 137)=some ⟨4,regular .W64 (.add (reg .rax .W64) (immediate 1))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 137 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_141 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 141)=some ⟨3,regular .W64 (.cmp (reg .rax .W64) (operand .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 141 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_146 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 146)=some ⟨8,regular .W32 (.nop 8)⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 146 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_154 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 154)=some ⟨11,regular .W16 (.nop 11)⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 154 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_165 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 165)=some ⟨11,regular .W16 (.nop 11)⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 165 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_176 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 176)=some ⟨4,regular .W8 (.mov (.mem (indexed .rdi .rax 0)) (operand .rsi .W8))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 176 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_180 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 180)=some ⟨5,regular .W8 (.mov (.mem (indexed .rdi .rax 1)) (operand .rsi .W8))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 180 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_185 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 185)=some ⟨4,regular .W64 (.add (reg .rax .W64) (immediate 2))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 185 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_189 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 189)=some ⟨3,regular .W64 (.cmp (reg .rax .W64) (operand .rcx .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 189 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_194 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 194)=some ⟨3,regular .W64 (.mov (reg .rax .W64) (operand .rdi .W64))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 194 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_197 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 197)=some ⟨1,regular .W64 .ret⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 197 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_198 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+.ofNat 198)=some ⟨2,regular .W32 (.xor (reg .rax .W32) (operand .rax .W32))⟩ := by
  exact fetchWith_of_loaded_at decodeFillScalar code 198 (by decide) (by rfl)

theorem reader_memset_scalar_fetch_10 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+10)=some ⟨6,.branch (some .z) (base+194)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 10 (by decide)
  change some (⟨6,Kind.branch (some .z) ((base+10)+6+Int64.ofInt (178))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memset_scalar_fetch_24 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+24)=some ⟨6,.branch (some .be) (base+198)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 24 (by decide)
  change some (⟨6,Kind.branch (some .be) ((base+24)+6+Int64.ofInt (168))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memset_scalar_fetch_55 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+55)=some ⟨2,.branch (some .z) (base+80)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 55 (by decide)
  change some (⟨2,Kind.branch (some .z) ((base+55)+2+Int64.ofInt (23))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memset_scalar_fetch_68 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+68)=some ⟨2,.branch (some .z) (base+98)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 68 (by decide)
  change some (⟨2,Kind.branch (some .z) ((base+68)+2+Int64.ofInt (28))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memset_scalar_fetch_96 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+96)=some ⟨2,.branch (some .nz) (base+80)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 96 (by decide)
  change some (⟨2,Kind.branch (some .nz) ((base+96)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memset_scalar_fetch_101 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+101)=some ⟨2,.branch (some .z) (base+202)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 101 (by decide)
  change some (⟨2,Kind.branch (some .z) ((base+101)+2+Int64.ofInt (99))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memset_scalar_fetch_126 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+126)=some ⟨2,.branch (some .nc) (base+194)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 126 (by decide)
  change some (⟨2,Kind.branch (some .nc) ((base+126)+2+Int64.ofInt (66))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memset_scalar_fetch_131 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+131)=some ⟨2,.branch (some .z) (base+176)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 131 (by decide)
  change some (⟨2,Kind.branch (some .z) ((base+131)+2+Int64.ofInt (43))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memset_scalar_fetch_144 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+144)=some ⟨2,.branch (some .nc) (base+194)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 144 (by decide)
  change some (⟨2,Kind.branch (some .nc) ((base+144)+2+Int64.ofInt (48))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memset_scalar_fetch_192 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+192)=some ⟨2,.branch (some .c) (base+176)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 192 (by decide)
  change some (⟨2,Kind.branch (some .c) ((base+192)+2+Int64.ofInt (-18))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memset_scalar_fetch_200 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+200)=some ⟨2,.branch none (base+106)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 200 (by decide)
  change some (⟨2,Kind.branch none ((base+200)+2+Int64.ofInt (-96))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

theorem reader_memset_scalar_fetch_205 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fetchFillScalar mem (base+205)=some ⟨2,.branch none (base+194)⟩ := by
  apply fetchWith_of_loaded_at decodeFillScalar code 205 (by decide)
  change some (⟨2,Kind.branch none ((base+205)+2+Int64.ofInt (-13))⟩ : Decoded)=_
  simp only [Int64.add_assoc]
  rfl

end Mochi.Machine.Mread
