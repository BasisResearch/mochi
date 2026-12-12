module

public import MochiMmap.VectorDecode
import all Kraken.X64.Semantics

@[expose] public section
namespace Mochi.Machine.Mmap

/-- Legacy SSE register writes preserve bits above the XMM destination.
MOVQ clears its high quadword, and the unpack reads both operands before writing. -/
def legacyVectorInstruction (decoded : VectorDecoded) (s : MachineState) : Effects :=
  let p : Std.Rco Int64 := ⟨s.pc,s.pc+.ofNat decoded.size⟩
  let next := fun d => Effects.done ⟨d,p.upper⟩
  .require_exec_access p fun _ =>
    match decoded.operation with
    | .movq destination source =>
        next (s.data.setAvxLegacyReg (.xmm destination) ((s.data.regs.get64 source).setWidth 128))
    | .unpackLowQ destination first second =>
        let low : BitVec 64 := (s.data.zmms.get (.xmm first)).take 64
        let high : BitVec 64 := (s.data.zmms.get (.xmm second)).take 64
        next (s.data.setAvxLegacyReg (.xmm destination) (high ++ low))
    | .store128 destination source =>
        @MachineData.setAvxLegacy .W128 ⟨fun _ => -1⟩ ⟨.W64⟩ s.data (.mem destination)
          (s.data.zmms.get (.xmm source)) p next false

theorem legacy_store_eq (s : MachineState) (size : Nat) (address : AddrExpr) (source : RegMm) :
    legacyVectorInstruction ⟨size,.store128 address source⟩ s =
      instruction ⟨size,.instruction (.avx .W64 .W128
        (.movups (.mem address) (.avx (.xmm source))))⟩ s := by
  rfl

namespace Encoding

/-- Field decoding for the legacy MOVQ, PUNPCKLQDQ and unaligned MOVUPS
forms emitted in the installed Linux client's private slice helper. -/
def legacyVectorRaw (bytes : List UInt8) : Option (VectorDecoded × List UInt8) := do
  match bytes with
  | 0x66 :: rex :: 0x0f :: 0x6e :: modrm :: tail =>
      if rex.toNat / 8 ≠ 9 ∨ modrm.toNat / 64 ≠ 3 then none else do
        let destination ← vectorRegister (modrm.toNat / 8 % 8) (rex.toNat / 4 % 2)
        let source ← extendedReg (modrm.toNat % 8) (rex.toNat % 2)
        return (⟨5,.movq destination source⟩,tail)
  | 0x66 :: 0x0f :: 0x6c :: modrm :: tail =>
      if modrm.toNat / 64 ≠ 3 then none else do
        let destination ← vectorRegister (modrm.toNat / 8 % 8) 0
        let source ← vectorRegister (modrm.toNat % 8) 0
        return (⟨4,.unpackLowQ destination destination source⟩,tail)
  | 0x0f :: 0x11 :: modrm :: operands =>
      let source ← vectorRegister (modrm.toNat / 8 % 8) 0
      let addressPrefix : Prefix := ⟨0,false,false,0,0,0,0⟩
      let (address,used,tail) ← memory addressPrefix (modrm.toNat / 64) (modrm.toNat % 8) operands
      return (⟨3+used,.store128 address source⟩,tail)
  | _ => none

def decodeLegacyVector (bytes : List UInt8) : Option (VectorDecoded × List UInt8) := do
  let (decoded,tail) ← legacyVectorRaw bytes
  if 0 < decoded.size ∧ decoded.size ≤ 15 ∧ decoded.size ≤ bytes.length ∧
      bytes.drop decoded.size = tail then some (decoded,tail) else none

theorem legacy_movq_decodes : decodeLegacyVector [0x66,0x48,0x0f,0x6e,0xc5] =
    some (⟨5,.movq .mm0 .rbp⟩,[]) := by rfl

theorem legacy_unpack_decodes : decodeLegacyVector [0x66,0x0f,0x6c,0xc0] =
    some (⟨4,.unpackLowQ .mm0 .mm0 .mm0⟩,[]) := by rfl

theorem legacy_store_decodes : decodeLegacyVector [0x0f,0x11,0x41,0x08] =
    some (⟨4,.store128 ⟨some (.reg .rcx),none,.int64 8⟩ .mm0⟩,[]) := by rfl

end Encoding
end Mochi.Machine.Mmap
