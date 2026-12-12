module

public import MochiMmap.Vector

@[expose] public section
namespace Mochi.Machine.Mmap.Encoding

/-- VEX register fields address the sixteen vector registers available in
64-bit mode. The upper register bank uses the inverted VEX.R field. -/
def vectorRegister (field extension : Nat) : Option RegMm :=
  let registers := [RegMm.mm0,.mm1,.mm2,.mm3,.mm4,.mm5,.mm6,.mm7,
    .mm8,.mm9,.mm10,.mm11,.mm12,.mm13,.mm14,.mm15]
  registers[field+8*extension]?

/-- Restricted VEX.128 field decoder for the emitted quadword move, low
quadword unpack, and unaligned packed-integer memory store. -/
def vectorRaw (bytes : List UInt8) : Option (VectorDecoded × List UInt8) := do
  match bytes with
  | 0xc4 :: map :: control :: 0x6e :: modrm :: tail =>
      if map.toNat % 32 ≠ 1 ∨ control ≠ 0xf9 ∨ modrm.toNat / 64 ≠ 3 then none else do
        let destination ← vectorRegister (modrm.toNat / 8 % 8) (1-map.toNat / 128)
        let source ← extendedReg (modrm.toNat % 8) (1-map.toNat / 32 % 2)
        return (⟨5,.movq destination source⟩,tail)
  | 0xc5 :: control :: opcode :: modrm :: operands =>
      if control.toNat / 4 % 2 ≠ 0 then none else do
        let destination ← vectorRegister (modrm.toNat / 8 % 8) (1-control.toNat / 128)
        if opcode = 0x6c ∧ control.toNat % 4 = 1 ∧ modrm.toNat / 64 = 3 then do
          let first ← vectorRegister (15-control.toNat / 8 % 16) 0
          let second ← vectorRegister (modrm.toNat % 8) 0
          return (⟨4,.unpackLowQ destination first second⟩,operands)
        else if opcode = 0x7f ∧ control.toNat % 4 = 2 ∧
            control.toNat / 8 % 16 = 15 ∧ modrm.toNat / 64 < 3 then do
          let addressPrefix : Prefix := ⟨2,true,false,0,0,0,0⟩
          let (address,used,tail) ← memory addressPrefix (modrm.toNat / 64) (modrm.toNat % 8) operands
          return (⟨4+used,.store128 address destination⟩,tail)
        else none
  | _ => none

/-- Exact consumption and the architectural maximum instruction size are
checked independently of the selected VEX form. -/
def decodeVector (bytes : List UInt8) : Option (VectorDecoded × List UInt8) := do
  let (decoded,tail) ← vectorRaw bytes
  if 0 < decoded.size ∧ decoded.size ≤ 15 ∧ decoded.size ≤ bytes.length ∧
      bytes.drop decoded.size = tail then some (decoded,tail) else none

theorem vector_movq_decodes : decodeVector [0xc4,0xe1,0xf9,0x6e,0xcd] =
    some (⟨5,.movq .mm1 .rbp⟩,[]) := by rfl

theorem vector_unpack_decodes : decodeVector [0xc5,0xf1,0x6c,0xc1] =
    some (⟨4,.unpackLowQ .mm0 .mm1 .mm1⟩,[]) := by rfl

theorem vector_store_decodes : decodeVector [0xc5,0xfa,0x7f,0x41,0x08] =
    some (⟨5,.store128 ⟨some (.reg .rcx),none,.int64 8⟩ .mm0⟩,[]) := by rfl

end Mochi.Machine.Mmap.Encoding
