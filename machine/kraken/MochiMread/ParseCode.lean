import MochiMread.ReaderComplete

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] returnsWith

def parseExtra (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match bytes with
  | 0x84::0xc0::tail => some (⟨2,regular .W8 (.test (reg .rax .W8) (operand .rax .W8))⟩,tail)
  | 0x49::0xf7::0xe0::tail => some (⟨3,regular .W64 (.mul (reg .r8 .W64))⟩,tail)
  | 0x0f::0xbe::0xc8::tail => some (⟨3,regular .W32 (.movsx (w' := .W8) (reg .rcx .W32) (reg .rax .W8))⟩,tail)
  | 0x48::0x63::0xc9::tail => some (⟨3,regular .W64 (.movsx (w' := .W32) (reg .rcx .W64) (reg .rcx .W32))⟩,tail)
  | _ => none

def decodeParserScalar (pc : Int64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match decodeFillScalar pc bytes with
  | some result => some result
  | none => parseExtra bytes

def fetchParserScalar (mem : DataMem) (pc : Int64) : Option Decoded :=
  fetchWith decodeParserScalar mem pc

theorem parser_scalar_existing {pc : Int64} {bytes tail : List UInt8} {decoded : Decoded}
    (existing : decodeFillScalar pc bytes=some (decoded,tail)) :
    decodeParserScalar pc bytes=some (decoded,tail) := by
  simp only [decodeParserScalar,existing]

def readerParseBytes : List UInt8 := [
  0xf, 0xb6, 0x7, 0x49, 0x89, 0xf1, 0x31, 0xf6, 0x84, 0xc0, 0x74, 0x50, 0x49, 0xb8, 0xcd, 0xcc,
  0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xeb, 0x39, 0xf, 0x1f, 0x84, 0x0, 0x0, 0x0, 0x0, 0x0,
  0xf, 0xbe, 0xc8, 0x83, 0xe9, 0x30, 0x48, 0x63, 0xc9, 0x48, 0x89, 0xca, 0x48, 0xf7, 0xd2, 0x48,
  0x89, 0xd0, 0x49, 0xf7, 0xe0, 0x48, 0xc1, 0xea, 0x3, 0x48, 0x39, 0xf2, 0x72, 0x1b, 0x48, 0x8d,
  0x4, 0xb6, 0x48, 0x83, 0xc7, 0x1, 0x48, 0x8d, 0x34, 0x41, 0xf, 0xb6, 0x7, 0x84, 0xc0, 0x74,
  0xb, 0x8d, 0x50, 0xd0, 0x80, 0xfa, 0x9, 0x76, 0xc7, 0x31, 0xc0, 0xc3, 0x49, 0x89, 0x31, 0xb8,
  0x1, 0x0, 0x0, 0x0, 0xc3]

theorem parser_extra_multiply : decodeParserScalar 0 [0x49,0xf7,0xe0]=
    some (⟨3,regular .W64 (.mul (reg .r8 .W64))⟩,[]) := by rfl

theorem parser_extra_byte_sign_extend : decodeParserScalar 0 [0x0f,0xbe,0xc8]=
    some (⟨3,regular .W32 (.movsx (w' := .W8) (reg .rcx .W32) (reg .rax .W8))⟩,[]) := by rfl

theorem parser_extra_word_sign_extend : decodeParserScalar 0 [0x48,0x63,0xc9]=
    some (⟨3,regular .W64 (.movsx (w' := .W32) (reg .rcx .W64) (reg .rcx .W32))⟩,[]) := by rfl

def scanParser : Nat → Int64 → List UInt8 → Option (List (Int64 × Decoded))
  | 0,_,[] => some []
  | 0,_,_ => none
  | fuel+1,pc,bytes => do
      if bytes.isEmpty then return []
      let (decoded,tail) ← decodeParserScalar pc bytes
      let rest ← scanParser fuel (pc+.ofNat decoded.size) tail
      return (pc,decoded)::rest

theorem parser_instruction_count : (scanParser 101 0 readerParseBytes).map List.length=some 32 := by rfl

end Mochi.Machine.Mread
