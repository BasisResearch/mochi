import MochiMmap.LinearStep
import MochiMmap.LegacyVectorFetch
import MochiMmap.VectorHeader
import MochiMmap.CanaryBase

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The two additional SIMD forms emitted in the constructor. Existing
vector and scalar instruction definitions are reused by the fallback engine. -/
inductive ConstructorVectorOperation where
  | insertQ (destination first : RegMm) (source : Reg64) (high : Bool)
  | loadQ (destination : RegMm) (source : AddrExpr)
  deriving Repr, DecidableEq

structure ConstructorVectorDecoded where
  size : Nat
  operation : ConstructorVectorOperation
  deriving Repr, DecidableEq

/-- VEX.128 insertion clears upper destination bits. Legacy MOVQ loads one
ordinary qword, clears the high XMM qword and preserves higher vector bits. -/
def constructorVectorInstruction (decoded : ConstructorVectorDecoded)
    (s : MachineState) : Effects :=
  let interval : Std.Rco Int64 := ⟨s.pc,s.pc+.ofNat decoded.size⟩
  let next := fun data => Effects.done ⟨data,interval.upper⟩
  .require_exec_access interval fun _ =>
    match decoded.operation with
    | .insertQ destination first source high =>
        let original := s.data.zmms.get (.xmm first)
        let inserted := s.data.regs.get64 source
        let result := if high then inserted ++ original.take 64
          else original.extractLsb' 64 64 ++ inserted
        next (s.data.setAvxReg (.xmm destination) result)
    | .loadQ destination source =>
        let address := (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩ source s.data.regs interval).zeroExtend 64
        s.data.load address .W64 fun value data =>
          next (data.setAvxLegacyReg (.xmm destination) (value.setWidth 128))

namespace Encoding

def constructorVectorRaw (bytes : List UInt8) :
    Option (ConstructorVectorDecoded × List UInt8) := do
  match bytes with
  | 0xc4 :: map :: control :: 0x22 :: modrm :: immediate :: tail =>
      if map.toNat % 32 ≠ 3 ∨ control.toNat / 128 ≠ 1 ∨
          control.toNat / 4 % 2 ≠ 0 ∨ control.toNat % 4 ≠ 1 ∨
          modrm.toNat / 64 ≠ 3 then none else do
        let destination ← vectorRegister (modrm.toNat / 8 % 8) (1-map.toNat / 128)
        let first ← vectorRegister (15-control.toNat / 8 % 16) 0
        let source ← extendedReg (modrm.toNat % 8) (1-map.toNat / 32 % 2)
        return (⟨6,.insertQ destination first source (immediate.toNat % 2 == 1)⟩,tail)
  | 0xf3 :: 0x0f :: 0x7e :: modrm :: operands =>
      if modrm.toNat / 64 = 3 then none else do
        let destination ← vectorRegister (modrm.toNat / 8 % 8) 0
        let addressPrefix : Prefix := ⟨0,false,false,0,0,0,0⟩
        let (address,used,tail) ← memory addressPrefix (modrm.toNat / 64) (modrm.toNat % 8) operands
        return (⟨4+used,.loadQ destination address⟩,tail)
  | _ => none

def decodeConstructorVector (bytes : List UInt8) :
    Option (ConstructorVectorDecoded × List UInt8) := do
  let (decoded,tail) ← constructorVectorRaw bytes
  if 0 < decoded.size ∧ decoded.size ≤ 15 ∧ decoded.size ≤ bytes.length ∧
      bytes.drop decoded.size = tail then some (decoded,tail) else none

end Encoding

def constructorVectorExact (bytes : List UInt8) : Option ConstructorVectorDecoded :=
  match decodeConstructorVector bytes with
  | some (decoded,[]) => some decoded
  | _ => none

def constructorVectorFetchAux (read : Nat → Option UInt8) :
    Nat → List UInt8 → Option ConstructorVectorDecoded
  | fuel, bytes =>
      match constructorVectorExact bytes with
      | some decoded => some decoded
      | none => match fuel with
        | 0 => none
        | n+1 => match read bytes.length with
          | none => none
          | some byte => constructorVectorFetchAux read n (bytes ++ [byte])

def constructorVectorFetch (mem : DataMem) (pc : Int64) : Option ConstructorVectorDecoded :=
  constructorVectorFetchAux (fun i => mem.get? (pc.toBitVec+BitVec.ofNat 64 i)) 15 []

/-- A successful additional SIMD fetch selects its effects. Every other case
uses the existing legacy/VEX engine with the caller's scalar decoder. -/
def stepConstructorVectorUsing (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) : Effects :=
  match constructorVectorFetch s.data.dmem s.pc with
  | some decoded => constructorVectorInstruction decoded s
  | none => stepLegacyVectorUsing lookup s

theorem stepConstructorVectorUsing_base (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (h : constructorVectorFetch s.data.dmem s.pc=none) :
    stepConstructorVectorUsing lookup s=stepLegacyVectorUsing lookup s := by
  simp only [stepConstructorVectorUsing,h]

theorem stepConstructorVectorUsing_constructor (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (decoded : ConstructorVectorDecoded)
    (h : constructorVectorFetch s.data.dmem s.pc=some decoded) :
    stepConstructorVectorUsing lookup s=constructorVectorInstruction decoded s := by
  simp only [stepConstructorVectorUsing,h]

def constructorInsertBytes : List UInt8 := [0xc4,0xc3,0xf1,0x22,0xc5,1]
def constructorLoadBytes : List UInt8 := [0xf3,0x0f,0x7e,0x44,0x24,8]

theorem constructor_insert_decodes : decodeConstructorVector constructorInsertBytes =
    some (⟨6,.insertQ .mm0 .mm1 .r13 true⟩,[]) := by rfl

theorem constructor_load_decodes : decodeConstructorVector constructorLoadBytes =
    some (⟨6,.loadQ .mm0 (memory .rsp 8)⟩,[]) := by rfl

theorem constructor_insert_effect (d : MachineData) (pc : Int64) :
    (constructorVectorInstruction ⟨6,.insertQ .mm0 .mm1 .r13 true⟩ ⟨d,pc⟩).All
      (fun t => t.data=d.setAvxReg (.xmm .mm0)
        (d.regs.r13.toBitVec ++ (d.zmms.get (.xmm .mm1)).take 64) ∧ t.pc=pc+6) := by
  simp [constructorVectorInstruction,Reg64s.get64,Effects.All]

theorem constructor_load_effect (d : MachineData) (pc : Int64) (word : Int)
    (h : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some word) :
    (constructorVectorInstruction ⟨6,.loadQ .mm0 (memory .rsp 8)⟩ ⟨d,pc⟩).All
      (fun t => t.data=d.setAvxLegacyReg (.xmm .mm0)
        ((BitVec.ofInt 64 word).setWidth 128) ∧ t.pc=pc+6) := by
  simp [constructorVectorInstruction,MachineData.load,base_address,Reg64s.get64,
    Width.bytes,Effects.All,h]

theorem constructor_insert_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec constructorInsertBytes) :
    constructorVectorFetch mem pc=some ⟨6,.insertQ .mm0 .mm1 .r13 true⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  have h4 := hc 4 (by decide)
  have h5 := hc 5 (by decide)
  simp [constructorInsertBytes] at h0 h1 h2 h3 h4 h5
  simp [constructorVectorFetch,constructorVectorFetchAux,constructorVectorExact,
    decodeConstructorVector,constructorVectorRaw,vectorRegister,extendedReg,
    memory,Encoding.unsigned,Encoding.signed,h0,h1,h2,h3,h4,h5]

theorem constructor_load_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec constructorLoadBytes) :
    constructorVectorFetch mem pc=some ⟨6,.loadQ .mm0 (memory .rsp 8)⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  have h4 := hc 4 (by decide)
  have h5 := hc 5 (by decide)
  simp [constructorLoadBytes] at h0 h1 h2 h3 h4 h5
  simp [constructorVectorFetch,constructorVectorFetchAux,constructorVectorExact,
    decodeConstructorVector,constructorVectorRaw,vectorRegister,extendedReg,
    Encoding.memory,Encoding.unsigned,Encoding.signed,h0,h1,h2,h3,h4,h5,
    Mochi.Machine.Mmap.memory]

/-- Every completion of a rejected byte prefix remains outside this extension. -/
theorem constructor_vector_aux_reject (read : Nat → Option UInt8) (fuel : Nat)
    (bytes : List UInt8) (h : ∀ tail, constructorVectorRaw (bytes++tail)=none) :
    constructorVectorFetchAux read fuel bytes=none := by
  have hexact : constructorVectorExact bytes=none := by
    have hr := h []
    simp only [List.append_nil] at hr
    simp [constructorVectorExact,decodeConstructorVector,hr]
  induction fuel generalizing bytes with
  | zero => simp only [constructorVectorFetchAux,hexact]
  | succ n ih =>
      rw [constructorVectorFetchAux,hexact]
      cases hr : read bytes.length with
      | none => rfl
      | some byte =>
          refine ih (bytes++[byte]) ?_ ?_
          · intro tail
            simpa only [List.append_assoc] using h ([byte]++tail)
          · have ht := h [byte]
            simp [constructorVectorExact,decodeConstructorVector,ht]

theorem constructor_vector_fetch_nonprefix (mem : DataMem) (pc : Int64) (byte : UInt8)
    (hbyte : mem.get? pc.toBitVec=some byte) (h4 : byte ≠ 0xc4) (hf3 : byte ≠ 0xf3) :
    constructorVectorFetch mem pc=none := by
  unfold constructorVectorFetch
  rw [constructorVectorFetchAux]
  simp only [show constructorVectorExact []=none by rfl]
  simp only [List.length_nil,BitVec.add_zero,hbyte]
  change constructorVectorFetchAux _ 14 [byte]=none
  apply constructor_vector_aux_reject
  intro tail
  simp [constructorVectorRaw,h4,hf3]

/-- The extended engine agrees exactly with the earlier engine away from
its two additional initial prefixes. -/
theorem stepConstructorVectorUsing_nonprefix
    (lookup : DataMem → Int64 → Option Encoding.Decoded) (s : MachineState) (byte : UInt8)
    (hb : s.data.dmem.get? s.pc.toBitVec=some byte) (h4 : byte ≠ 0xc4) (hf3 : byte ≠ 0xf3) :
    stepConstructorVectorUsing lookup s=stepLegacyVectorUsing lookup s := by
  exact stepConstructorVectorUsing_base lookup s
    (constructor_vector_fetch_nonprefix s.data.dmem s.pc byte hb h4 hf3)

/-- The inserted upper qword is the native map pointer and the retained
lower qword is the class pointer produced by the preceding VMOVQ. -/
theorem constructor_insert_fields (d : MachineData) :
    let moved := d.setAvxReg (.xmm .mm1) (d.regs.rbp.toBitVec.setWidth 128)
    let result := moved.setAvxReg (.xmm .mm0)
      (moved.regs.r13.toBitVec ++ (moved.zmms.get (.xmm .mm1)).take 64)
    result.zmms.get (.xmm .mm0)=d.regs.r13.toBitVec ++ d.regs.rbp.toBitVec := by
  dsimp only
  rw [vex_xmm0_set,vex_moved_low]
  rfl

theorem constructor_load_fields (d : MachineData) (word : Int) :
    (d.setAvxLegacyReg (.xmm .mm0) ((BitVec.ofInt 64 word).setWidth 128)).zmms.get (.xmm .mm0)=
      (BitVec.ofInt 64 word).setWidth 128 :=
  legacy_xmm0_set d _

theorem constructor_insert_loaded (execute : MachineState → Effects)
    (lookup : DataMem → Int64 → Option Encoding.Decoded) (d : MachineData)
    (pc stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepConstructorVectorUsing lookup ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec constructorInsertBytes) (hs : pc ≠ stop)
    (cont : runsWith execute stop post fuel
      ⟨d.setAvxReg (.xmm .mm0)
        (d.regs.r13.toBitVec ++ (d.zmms.get (.xmm .mm1)).take 64),pc+6⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_next execute d _ pc (pc+6) stop fuel post hs ?_ cont
  rw [hcode,stepConstructorVectorUsing_constructor lookup ⟨d,pc⟩ _
    (constructor_insert_fetch pc hc)]
  exact constructor_insert_effect d pc

theorem constructor_load_loaded (execute : MachineState → Effects)
    (lookup : DataMem → Int64 → Option Encoding.Decoded) (d : MachineData)
    (pc stop : Int64) (word : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepConstructorVectorUsing lookup ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec constructorLoadBytes) (hs : pc ≠ stop)
    (hword : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some word)
    (cont : runsWith execute stop post fuel
      ⟨d.setAvxLegacyReg (.xmm .mm0) ((BitVec.ofInt 64 word).setWidth 128),pc+6⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_next execute d _ pc (pc+6) stop fuel post hs ?_ cont
  rw [hcode,stepConstructorVectorUsing_constructor lookup ⟨d,pc⟩ _
    (constructor_load_fetch pc hc)]
  exact constructor_load_effect d pc word hword

/-- A C4 instruction with another opcode retains the previous vector engine. -/
theorem constructor_vector_fetch_noninsert (mem : DataMem) (pc : Int64)
    (map control opcode : UInt8)
    (h0 : mem.get? pc.toBitVec=some 0xc4)
    (h1 : mem.get? (pc.toBitVec+1#64)=some map)
    (h2 : mem.get? (pc.toBitVec+2#64)=some control)
    (h3 : mem.get? (pc.toBitVec+3#64)=some opcode) (hop : opcode ≠ 0x22) :
    constructorVectorFetch mem pc=none := by
  unfold constructorVectorFetch
  rw [constructorVectorFetchAux]
  simp only [show constructorVectorExact []=none by rfl]
  simp only [List.length_nil,BitVec.add_zero,h0]
  change constructorVectorFetchAux _ 14 [0xc4]=none
  rw [constructorVectorFetchAux]
  simp only [show constructorVectorExact [0xc4]=none by rfl]
  simp only [List.length_cons,List.length_nil,show BitVec.ofNat 64 1=1#64 by rfl,h1]
  change constructorVectorFetchAux _ 13 [0xc4,map]=none
  rw [constructorVectorFetchAux]
  simp only [show constructorVectorExact [0xc4,map]=none by rfl]
  simp only [List.length_cons,List.length_nil,show BitVec.ofNat 64 2=2#64 by rfl,h2]
  change constructorVectorFetchAux _ 12 [0xc4,map,control]=none
  rw [constructorVectorFetchAux]
  simp only [show constructorVectorExact [0xc4,map,control]=none by rfl]
  simp only [List.length_cons,List.length_nil,show BitVec.ofNat 64 3=3#64 by rfl,h3]
  change constructorVectorFetchAux _ 11 [0xc4,map,control,opcode]=none
  apply constructor_vector_aux_reject
  intro tail
  simp [constructorVectorRaw,hop]

/-- ENDBR64 and other F3/0F opcodes keep their previous scalar or vector semantics. -/
theorem constructor_vector_fetch_nonload (mem : DataMem) (pc : Int64) (opcode : UInt8)
    (h0 : mem.get? pc.toBitVec=some 0xf3)
    (h1 : mem.get? (pc.toBitVec+1#64)=some 0x0f)
    (h2 : mem.get? (pc.toBitVec+2#64)=some opcode) (hop : opcode ≠ 0x7e) :
    constructorVectorFetch mem pc=none := by
  unfold constructorVectorFetch
  rw [constructorVectorFetchAux]
  simp only [show constructorVectorExact []=none by rfl]
  simp only [List.length_nil,BitVec.add_zero,h0]
  change constructorVectorFetchAux _ 14 [0xf3]=none
  rw [constructorVectorFetchAux]
  simp only [show constructorVectorExact [0xf3]=none by rfl]
  simp only [List.length_cons,List.length_nil,show BitVec.ofNat 64 1=1#64 by rfl,h1]
  change constructorVectorFetchAux _ 13 [0xf3,0x0f]=none
  rw [constructorVectorFetchAux]
  simp only [show constructorVectorExact [0xf3,0x0f]=none by rfl]
  simp only [List.length_cons,List.length_nil,show BitVec.ofNat 64 2=2#64 by rfl,h2]
  change constructorVectorFetchAux _ 12 [0xf3,0x0f,opcode]=none
  apply constructor_vector_aux_reject
  intro tail
  simp [constructorVectorRaw,hop]

end Mochi.Machine.Mmap
