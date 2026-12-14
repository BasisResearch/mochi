import MochiMread.FillVector

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap.Encoding

/-- Decode the VEX forms used by the captured reader fill loop. The checked
prefix fields exclude reserved register operands and other vector lengths. -/
def fillVectorRaw (bytes : List UInt8) : Option (FillVectorDecoded × List UInt8) := do
  match bytes with
  | 0xc5 :: 0xf8 :: 0x77 :: tail => return (⟨3,.clearUpper⟩,tail)
  | 0xc5 :: control :: 0x6e :: modrm :: tail =>
      if control.toNat % 128 ≠ 0x79 ∨ modrm.toNat / 64 ≠ 3 then none else do
        let destination ← vectorRegister (modrm.toNat / 8 % 8) (1-control.toNat / 128)
        let source ← extendedReg (modrm.toNat % 8) 0
        return (⟨4,.moveDword destination source⟩,tail)
  | 0xc4 :: map :: 0x7d :: 0x78 :: modrm :: tail =>
      if map.toNat % 32 ≠ 2 ∨ modrm.toNat / 64 ≠ 3 then none else do
        let destination ← vectorRegister (modrm.toNat / 8 % 8) (1-map.toNat / 128)
        let source ← vectorRegister (modrm.toNat % 8) (1-map.toNat / 32 % 2)
        return (⟨5,.broadcastByte256 destination source⟩,tail)
  | 0xc5 :: control :: 0x7f :: modrm :: operands =>
      if control.toNat % 128 ≠ 0x7e ∨ modrm.toNat / 64 ≥ 3 then none else do
        let source ← vectorRegister (modrm.toNat / 8 % 8) (1-control.toNat / 128)
        let addressPrefix : Prefix := ⟨2,true,false,0,0,0,0⟩
        let (address,used,tail) ← memory addressPrefix (modrm.toNat / 64) (modrm.toNat % 8) operands
        return (⟨4+used,.store256 address source⟩,tail)
  | _ => none

def decodeFillVector (bytes : List UInt8) : Option (FillVectorDecoded × List UInt8) := do
  let (decoded,tail) ← fillVectorRaw bytes
  if 0 < decoded.size ∧ decoded.size ≤ 15 ∧ decoded.size ≤ bytes.length ∧
      bytes.drop decoded.size=tail then some (decoded,tail) else none

theorem fill_move_decodes : decodeFillVector [0xc5,0xf9,0x6e,0xc6]=
    some (⟨4,.moveDword .mm0 .rsi⟩,[]) := by rfl

theorem fill_broadcast_decodes : decodeFillVector [0xc4,0xe2,0x7d,0x78,0xc0]=
    some (⟨5,.broadcastByte256 .mm0 .mm0⟩,[]) := by rfl

theorem fill_store_rdi_decodes : decodeFillVector [0xc5,0xfe,0x7f,0x07]=
    some (⟨4,.store256 ⟨some (.reg .rdi),none,.int64 0⟩ .mm0⟩,[]) := by rfl

theorem fill_store_rdx_decodes : decodeFillVector [0xc5,0xfe,0x7f,0x02]=
    some (⟨4,.store256 ⟨some (.reg .rdx),none,.int64 0⟩ .mm0⟩,[]) := by rfl

theorem fill_store_previous_decodes : decodeFillVector [0xc5,0xfe,0x7f,0x42,0xe0]=
    some (⟨5,.store256 ⟨some (.reg .rdx),none,.int64 (-32)⟩ .mm0⟩,[]) := by rfl

theorem fill_clear_decodes : decodeFillVector [0xc5,0xf8,0x77]=
    some (⟨3,.clearUpper⟩,[]) := by rfl

theorem fill_move_reject_length : decodeFillVector [0xc5,0xfd,0x6e,0xc6]=none := by rfl

theorem fill_broadcast_reject_reserved : decodeFillVector [0xc4,0xe2,0x75,0x78,0xc0]=none := by rfl

theorem fill_store_reject_register : decodeFillVector [0xc5,0xfe,0x7f,0xc0]=none := by rfl

theorem fill_clear_reject_reserved : decodeFillVector [0xc5,0xf0,0x77]=none := by rfl

end Mochi.Machine.Mread

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

def fillVectorExact (bytes : List UInt8) : Option FillVectorDecoded :=
  match decodeFillVector bytes with
  | some (decoded,[]) => some decoded
  | _ => none

def fillVectorFetchAux (read : Nat → Option UInt8) : Nat → List UInt8 → Option FillVectorDecoded
  | fuel, bytes =>
    match fillVectorExact bytes with
    | some decoded => some decoded
    | none => match fuel with
      | 0 => none
      | n+1 => match read bytes.length with
        | none => none
        | some byte => fillVectorFetchAux read n (bytes ++ [byte])

def fillVectorFetch (mem : DataMem) (pc : Int64) : Option FillVectorDecoded :=
  fillVectorFetchAux (fun i => mem.get? (pc.toBitVec+BitVec.ofNat 64 i)) 15 []

def stepFill (state : MachineState) : Effects :=
  if state.data.dmem.get? state.pc.toBitVec=some 0xc4 ∨
      state.data.dmem.get? state.pc.toBitVec=some 0xc5 then
    match fillVectorFetch state.data.dmem state.pc with
    | some decoded => fillVectorInstruction decoded state
    | none => .unimplemented "unsupported fill VEX instruction bytes"
  else stepWith fetchE state

theorem step_fill_scalar (state : MachineState)
    (four : state.data.dmem.get? state.pc.toBitVec ≠ some 0xc4)
    (five : state.data.dmem.get? state.pc.toBitVec ≠ some 0xc5) :
    stepFill state=stepWith fetchE state := by
  simp only [stepFill,four,five,or_self,↓reduceIte]

theorem step_fill_vector (state : MachineState) (decoded : FillVectorDecoded)
    (hasPrefix : state.data.dmem.get? state.pc.toBitVec=some 0xc4 ∨
      state.data.dmem.get? state.pc.toBitVec=some 0xc5)
    (fetched : fillVectorFetch state.data.dmem state.pc=some decoded) :
    stepFill state=fillVectorInstruction decoded state := by
  simp only [stepFill,hasPrefix,↓reduceIte,fetched]

theorem fill_fetchAux_of_bytes {read : Nat → Option UInt8} {code : List UInt8}
    (loaded : ∀ i, i < code.length → read i=code[i]?)
    {fuel : Nat} {bytes : List UInt8} {decoded : FillVectorDecoded}
    (fetched : fillVectorFetchAux (fun i => code[i]?) fuel bytes=some decoded) :
    fillVectorFetchAux read fuel bytes=some decoded := by
  induction fuel generalizing bytes with
  | zero =>
    cases exactBytes : fillVectorExact bytes <;>
      simpa [fillVectorFetchAux,exactBytes] using fetched
  | succ n induction =>
    cases exactBytes : fillVectorExact bytes with
    | some instruction => simpa [fillVectorFetchAux,exactBytes] using fetched
    | none =>
      cases nextByte : code[bytes.length]? with
      | none => simp [fillVectorFetchAux,exactBytes,nextByte] at fetched
      | some byte =>
        have small : bytes.length < code.length := List.getElem?_eq_some_iff.mp nextByte |>.1
        have readByte := (loaded bytes.length small).trans nextByte
        simp only [fillVectorFetchAux,exactBytes,nextByte] at fetched
        simpa only [fillVectorFetchAux,exactBytes,readByte] using induction fetched

theorem fill_fetch_of_loaded_at {mem : DataMem} {base : Int64} {code : List UInt8}
    (loaded : BytesAt mem base.toBitVec code) (pc : Nat) (small : pc < code.length)
    {decoded : FillVectorDecoded}
    (fetched : fillVectorFetchAux (fun i => (code.drop pc)[i]?) 15 []=some decoded) :
    fillVectorFetch mem (base+.ofNat pc)=some decoded := by
  apply fill_fetchAux_of_bytes (code := code.drop pc) ?_ fetched
  intro index bounded
  have selected : pc+index < code.length := by
    simp only [List.length_drop] at bounded
    omega
  have readByte := loaded (pc+index) selected
  change mem.get? (base.toBitVec+BitVec.ofNat 64 (pc+index))=some code[pc+index]! at readByte
  have address : (base+Int64.ofNat pc).toBitVec+BitVec.ofNat 64 index=
      base.toBitVec+BitVec.ofNat 64 (pc+index) := by
    simp [BitVec.ofNat_add,BitVec.add_assoc]
  rw [address,readByte]
  rw [List.getElem?_drop,List.getElem?_eq_getElem selected,getElem!_pos code (pc+index) selected]

def readerMemsetBytes : List UInt8 := [0xf3,0xf,0x1e,0xfa,0x48,0x89,0xd1,0x48,0x85,0xd2,0xf,0x84,0xb2,0x0,0x0,0x0,0x48,0x8d,0x42,0xff,0x48,0x83,0xf8,0x1e,0xf,0x86,0xa8,0x0,0x0,0x0,0x48,0x89,0xc8,0xc5,0xf9,0x6e,0xc6,0x48,0x89,0xfa,0x48,0x83,0xe0,0xe0,0xc4,0xe2,0x7d,0x78,0xc0,0x4c,0x8d,0x4,0x7,0xa8,0x20,0x74,0x17,0x48,0x8d,0x57,0x20,0xc5,0xfe,0x7f,0x7,0x4c,0x39,0xc2,0x74,0x1c,0x66,0x2e,0xf,0x1f,0x84,0x0,0x0,0x0,0x0,0x0,0xc5,0xfe,0x7f,0x2,0x48,0x83,0xc2,0x40,0xc5,0xfe,0x7f,0x42,0xe0,0x4c,0x39,0xc2,0x75,0xee,0x48,0x39,0xc1,0x74,0x63,0xc5,0xf8,0x77,0x48,0x89,0xc2,0x40,0x88,0x34,0x7,0x48,0x83,0xc0,0x1,0x48,0xf7,0xd2,0x48,0x1,0xca,0x48,0x39,0xc8,0x73,0x42,0x83,0xe2,0x1,0x74,0x2b,0x40,0x88,0x34,0x7,0x48,0x83,0xc0,0x1,0x48,0x39,0xc8,0x73,0x30,0xf,0x1f,0x84,0x0,0x0,0x0,0x0,0x0,0x66,0x66,0x2e,0xf,0x1f,0x84,0x0,0x0,0x0,0x0,0x0,0x66,0x66,0x2e,0xf,0x1f,0x84,0x0,0x0,0x0,0x0,0x0,0x40,0x88,0x34,0x7,0x40,0x88,0x74,0x7,0x1,0x48,0x83,0xc0,0x2,0x48,0x39,0xc8,0x72,0xee,0x48,0x89,0xf8,0xc3,0x31,0xc0,0xeb,0xa0,0xc5,0xf8,0x77,0xeb,0xf3]

theorem reader_memset_vector_fetch_33 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fillVectorFetch mem (base+.ofNat 33)=some ⟨4,.moveDword .mm0 .rsi⟩ := by
  exact fill_fetch_of_loaded_at code 33 (by decide) (by rfl)

theorem reader_memset_vector_fetch_44 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fillVectorFetch mem (base+.ofNat 44)=some ⟨5,.broadcastByte256 .mm0 .mm0⟩ := by
  exact fill_fetch_of_loaded_at code 44 (by decide) (by rfl)

theorem reader_memset_vector_fetch_61 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fillVectorFetch mem (base+.ofNat 61)=some ⟨4,.store256 ⟨some (.reg .rdi),none,.int64 0⟩ .mm0⟩ := by
  exact fill_fetch_of_loaded_at code 61 (by decide) (by rfl)

theorem reader_memset_vector_fetch_80 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fillVectorFetch mem (base+.ofNat 80)=some ⟨4,.store256 ⟨some (.reg .rdx),none,.int64 0⟩ .mm0⟩ := by
  exact fill_fetch_of_loaded_at code 80 (by decide) (by rfl)

theorem reader_memset_vector_fetch_88 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fillVectorFetch mem (base+.ofNat 88)=some ⟨5,.store256 ⟨some (.reg .rdx),none,.int64 (-32)⟩ .mm0⟩ := by
  exact fill_fetch_of_loaded_at code 88 (by decide) (by rfl)

theorem reader_memset_vector_fetch_103 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fillVectorFetch mem (base+.ofNat 103)=some ⟨3,.clearUpper⟩ := by
  exact fill_fetch_of_loaded_at code 103 (by decide) (by rfl)

theorem reader_memset_vector_fetch_202 {mem : DataMem} (base : Int64)
    (code : BytesAt mem base.toBitVec readerMemsetBytes) :
    fillVectorFetch mem (base+.ofNat 202)=some ⟨3,.clearUpper⟩ := by
  exact fill_fetch_of_loaded_at code 202 (by decide) (by rfl)

end Mochi.Machine.Mread
