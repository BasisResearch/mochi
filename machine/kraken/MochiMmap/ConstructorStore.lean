import MochiMmap.ConstructorVector

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The legacy XMM-to-memory MOVQ form used to save the constructor class pointer. -/
structure ConstructorStoreDecoded where
  size : Nat
  destination : AddrExpr
  source : RegMm
  deriving Repr, DecidableEq

/-- MOVQ writes exactly the low qword and retains every register and flag. -/
def constructorStoreInstruction (decoded : ConstructorStoreDecoded)
    (s : MachineState) : Effects :=
  let interval : Std.Rco Int64 := ⟨s.pc,s.pc+.ofNat decoded.size⟩
  .require_exec_access interval fun _ =>
    let address := (@AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩ decoded.destination s.data.regs interval).zeroExtend 64
    s.data.store address ((s.data.zmms.get (.xmm decoded.source)).take 64)
      (fun data => .done ⟨data,interval.upper⟩)

namespace Encoding

def constructorStoreRaw (bytes : List UInt8) :
    Option (ConstructorStoreDecoded × List UInt8) := do
  match bytes with
  | 0x66 :: 0x0f :: 0xd6 :: modrm :: operands =>
      if modrm.toNat / 64 = 3 then none else do
        let source ← vectorRegister (modrm.toNat / 8 % 8) 0
        let addressPrefix : Prefix := ⟨0,false,false,0,0,0,0⟩
        let (address,used,tail) ← memory addressPrefix (modrm.toNat / 64) (modrm.toNat % 8) operands
        return (⟨4+used,address,source⟩,tail)
  | _ => none

def decodeConstructorStore (bytes : List UInt8) :
    Option (ConstructorStoreDecoded × List UInt8) := do
  let (decoded,tail) ← constructorStoreRaw bytes
  if 0 < decoded.size ∧ decoded.size ≤ 15 ∧ decoded.size ≤ bytes.length ∧
      bytes.drop decoded.size = tail then some (decoded,tail) else none

end Encoding

def constructorStoreExact (bytes : List UInt8) : Option ConstructorStoreDecoded :=
  match decodeConstructorStore bytes with
  | some (decoded,[]) => some decoded
  | _ => none

def constructorStoreFetchAux (read : Nat → Option UInt8) :
    Nat → List UInt8 → Option ConstructorStoreDecoded
  | fuel, bytes =>
      match constructorStoreExact bytes with
      | some decoded => some decoded
      | none => match fuel with
        | 0 => none
        | n+1 => match read bytes.length with
          | none => none
          | some byte => constructorStoreFetchAux read n (bytes ++ [byte])

def constructorStoreFetch (mem : DataMem) (pc : Int64) : Option ConstructorStoreDecoded :=
  constructorStoreFetchAux (fun i => mem.get? (pc.toBitVec+BitVec.ofNat 64 i)) 15 []

/-- Rejected stores retain the complete earlier constructor engine. -/
def stepConstructorStoreUsing (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) : Effects :=
  match constructorStoreFetch s.data.dmem s.pc with
  | some decoded => constructorStoreInstruction decoded s
  | none => stepConstructorVectorUsing lookup s

theorem stepConstructorStoreUsing_base (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (h : constructorStoreFetch s.data.dmem s.pc=none) :
    stepConstructorStoreUsing lookup s=stepConstructorVectorUsing lookup s := by
  simp only [stepConstructorStoreUsing,h]

theorem stepConstructorStoreUsing_store (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (s : MachineState) (decoded : ConstructorStoreDecoded)
    (h : constructorStoreFetch s.data.dmem s.pc=some decoded) :
    stepConstructorStoreUsing lookup s=constructorStoreInstruction decoded s := by
  simp only [stepConstructorStoreUsing,h]

def constructorClassSpillBytes : List UInt8 := [0x66,0x0f,0xd6,0x44,0x24,8]

theorem constructor_class_spill_decodes : decodeConstructorStore constructorClassSpillBytes =
    some (⟨6,Mochi.Machine.Mmap.memory .rsp 8,.mm0⟩,[]) := by rfl

theorem constructor_class_spill_fetch {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec constructorClassSpillBytes) :
    constructorStoreFetch mem pc=some ⟨6,Mochi.Machine.Mmap.memory .rsp 8,.mm0⟩ := by
  have h0 := hc 0 (by decide)
  have h1 := hc 1 (by decide)
  have h2 := hc 2 (by decide)
  have h3 := hc 3 (by decide)
  have h4 := hc 4 (by decide)
  have h5 := hc 5 (by decide)
  simp [constructorClassSpillBytes] at h0 h1 h2 h3 h4 h5
  simp [constructorStoreFetch,constructorStoreFetchAux,constructorStoreExact,
    decodeConstructorStore,constructorStoreRaw,vectorRegister,extendedReg,Encoding.memory,
    Encoding.unsigned,Encoding.signed,Mochi.Machine.Mmap.memory,h0,h1,h2,h3,h4,h5]

theorem constructor_class_spill_effect (d : MachineData) (pc : Int64) (oldWord : Int)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some oldWord) :
    (constructorStoreInstruction ⟨6,Mochi.Machine.Mmap.memory .rsp 8,.mm0⟩ ⟨d,pc⟩).All
      (fun t => t.data={d with
        dmem := Mem.storeInt d.dmem (d.regs.rsp.toBitVec+8#64) 8
          ((d.zmms.get (.xmm .mm0)).take 64).toInt} ∧ t.pc=pc+6) := by
  simp [constructorStoreInstruction,MachineData.store,base_address,Reg64s.get64,
    Width.bytes,Effects.All,hslot]

theorem constructor_store_aux_reject (read : Nat → Option UInt8) (fuel : Nat)
    (bytes : List UInt8) (h : ∀ tail, constructorStoreRaw (bytes++tail)=none) :
    constructorStoreFetchAux read fuel bytes=none := by
  have hexact : constructorStoreExact bytes=none := by
    have hr := h []
    simp only [List.append_nil] at hr
    simp [constructorStoreExact,decodeConstructorStore,hr]
  induction fuel generalizing bytes with
  | zero => simp only [constructorStoreFetchAux,hexact]
  | succ n ih =>
      rw [constructorStoreFetchAux,hexact]
      cases hr : read bytes.length with
      | none => rfl
      | some byte =>
          refine ih (bytes++[byte]) ?_ ?_
          · intro tail
            simpa only [List.append_assoc] using h ([byte]++tail)
          · have ht := h [byte]
            simp [constructorStoreExact,decodeConstructorStore,ht]

theorem constructor_store_fetch_nonprefix (mem : DataMem) (pc : Int64) (byte : UInt8)
    (hbyte : mem.get? pc.toBitVec=some byte) (h66 : byte ≠ 0x66) :
    constructorStoreFetch mem pc=none := by
  unfold constructorStoreFetch
  rw [constructorStoreFetchAux]
  simp only [show constructorStoreExact []=none by rfl]
  simp only [List.length_nil,BitVec.add_zero,hbyte]
  change constructorStoreFetchAux _ 14 [byte]=none
  apply constructor_store_aux_reject
  intro tail
  simp [constructorStoreRaw,h66]

theorem stepConstructorStoreUsing_nonprefix
    (lookup : DataMem → Int64 → Option Encoding.Decoded) (s : MachineState) (byte : UInt8)
    (hb : s.data.dmem.get? s.pc.toBitVec=some byte) (h66 : byte ≠ 0x66) :
    stepConstructorStoreUsing lookup s=stepConstructorVectorUsing lookup s := by
  exact stepConstructorStoreUsing_base lookup s
    (constructor_store_fetch_nonprefix s.data.dmem s.pc byte hb h66)

theorem constructor_store_fetch_nonopcode (mem : DataMem) (pc : Int64) (opcode : UInt8)
    (h0 : mem.get? pc.toBitVec=some 0x66)
    (h1 : mem.get? (pc.toBitVec+1#64)=some 0x0f)
    (h2 : mem.get? (pc.toBitVec+2#64)=some opcode) (hop : opcode ≠ 0xd6) :
    constructorStoreFetch mem pc=none := by
  unfold constructorStoreFetch
  rw [constructorStoreFetchAux]
  simp only [show constructorStoreExact []=none by rfl]
  simp only [List.length_nil,BitVec.add_zero,h0]
  change constructorStoreFetchAux _ 14 [0x66]=none
  rw [constructorStoreFetchAux]
  simp only [show constructorStoreExact [0x66]=none by rfl]
  simp only [List.length_cons,List.length_nil,show BitVec.ofNat 64 1=1#64 by rfl,h1]
  change constructorStoreFetchAux _ 13 [0x66,0x0f]=none
  rw [constructorStoreFetchAux]
  simp only [show constructorStoreExact [0x66,0x0f]=none by rfl]
  simp only [List.length_cons,List.length_nil,h2]
  change constructorStoreFetchAux _ 12 [0x66,0x0f,opcode]=none
  apply constructor_store_aux_reject
  intro tail
  simp [constructorStoreRaw,hop]

theorem constructor_class_spill_loaded (execute : MachineState → Effects)
    (lookup : DataMem → Int64 → Option Encoding.Decoded) (d : MachineData)
    (pc stop : Int64) (oldWord : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩=stepConstructorStoreUsing lookup ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec constructorClassSpillBytes) (hs : pc ≠ stop)
    (hword : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8=some oldWord)
    (cont : runsWith execute stop post fuel
      ⟨{d with
        dmem := Mem.storeInt d.dmem (d.regs.rsp.toBitVec+8#64) 8
          ((d.zmms.get (.xmm .mm0)).take 64).toInt},pc+6⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_next execute d _ pc (pc+6) stop fuel post hs ?_ cont
  rw [hcode,stepConstructorStoreUsing_store lookup ⟨d,pc⟩ _
    (constructor_class_spill_fetch pc hc)]
  exact constructor_class_spill_effect d pc oldWord hword

end Mochi.Machine.Mmap
