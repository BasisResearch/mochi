import MochiMmap.LegacyVector
import MochiMmap.Vector
import MochiMmap.Rules
import MochiMmap.LegacyVectorReject
import MochiMmap.LegacyVectorFetch
import Kraken.X64.Semantics

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- MOVQ prepares the low header word independently of earlier vector state. -/
theorem vex_moved_low (d : MachineData) :
    ((d.setAvxReg (.xmm .mm1) (d.regs.rbp.toBitVec.setWidth 128)).zmms.get (.xmm .mm1)).take 64 =
      d.regs.rbp.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [MachineData.setAvxReg,RegZmms.set,RegZmms.set512,RegZmms.get,RegZmms.get512,
    AvxReg.base,BitVec.take,hi,show i < 512 by omega]

theorem legacy_moved_low (d : MachineData) :
    ((d.setAvxLegacyReg (.xmm .mm0) (d.regs.rbp.toBitVec.setWidth 128)).zmms.get (.xmm .mm0)).take 64 =
      d.regs.rbp.toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [MachineData.setAvxLegacyReg,RegZmms.setLegacy,RegZmms.set512,RegZmms.get,RegZmms.get512,
    AvxReg.base,BitVec.take,BitVec.replaceLow,BitVec.drop,hi]
  rw [BitVec.getLsbD_append]
  simp [hi,show i < 128 by omega]

theorem vex_movq_effect (d : MachineData) (pc : Int64) :
    (vectorInstruction ⟨5,.movq .mm1 .rbp⟩ ⟨d,pc⟩).All
      (fun t => t.data = d.setAvxReg (.xmm .mm1) (d.regs.rbp.toBitVec.setWidth 128) ∧ t.pc = pc+5) := by
  simp [vectorInstruction,Reg64s.get64,Effects.All]

theorem legacy_movq_effect (d : MachineData) (pc : Int64) :
    (legacyVectorInstruction ⟨5,.movq .mm0 .rbp⟩ ⟨d,pc⟩).All
      (fun t => t.data = d.setAvxLegacyReg (.xmm .mm0) (d.regs.rbp.toBitVec.setWidth 128) ∧ t.pc = pc+5) := by
  simp [legacyVectorInstruction,Reg64s.get64,Effects.All]

theorem vex_xmm0_set (d : MachineData) (value : BitVec 128) :
    (d.setAvxReg (.xmm .mm0) value).zmms.get (.xmm .mm0) = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 128 at hi
  simp [MachineData.setAvxReg,RegZmms.set,RegZmms.set512,RegZmms.get,RegZmms.get512,
    AvxReg.base,BitVec.take,hi,show i < 512 by omega]

theorem legacy_xmm0_set (d : MachineData) (value : BitVec 128) :
    (d.setAvxLegacyReg (.xmm .mm0) value).zmms.get (.xmm .mm0) = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 128 at hi
  simp [MachineData.setAvxLegacyReg,RegZmms.setLegacy,RegZmms.set512,RegZmms.get,RegZmms.get512,
    AvxReg.base,BitVec.take,BitVec.replaceLow,BitVec.drop,hi]
  rw [BitVec.getLsbD_append]
  simp [hi]

theorem vex_unpack_effect (d : MachineData) (pc : Int64) :
    (vectorInstruction ⟨4,.unpackLowQ .mm0 .mm1 .mm1⟩ ⟨d,pc⟩).All
      (fun t => t.data = d.setAvxReg (.xmm .mm0)
        ((d.zmms.get (.xmm .mm1)).take 64 ++ (d.zmms.get (.xmm .mm1)).take 64) ∧ t.pc = pc+4) := by
  simp [vectorInstruction,Effects.All]

theorem legacy_unpack_effect (d : MachineData) (pc : Int64) :
    (legacyVectorInstruction ⟨4,.unpackLowQ .mm0 .mm0 .mm0⟩ ⟨d,pc⟩).All
      (fun t => t.data = d.setAvxLegacyReg (.xmm .mm0)
        ((d.zmms.get (.xmm .mm0)).take 64 ++ (d.zmms.get (.xmm .mm0)).take 64) ∧ t.pc = pc+4) := by
  simp [legacyVectorInstruction,Effects.All]

/-- VEX header initialisation duplicates the exact size word into both lanes. -/
theorem vex_header_dup (d : MachineData) :
    let moved := d.setAvxReg (.xmm .mm1) (d.regs.rbp.toBitVec.setWidth 128)
    let value := (moved.zmms.get (.xmm .mm1)).take 64
    (moved.setAvxReg (.xmm .mm0) (value ++ value)).zmms.get (.xmm .mm0) =
      d.regs.rbp.toBitVec ++ d.regs.rbp.toBitVec := by
  dsimp only
  rw [vex_xmm0_set,vex_moved_low]

/-- Legacy header initialisation yields the same two size words. -/
theorem legacy_header_dup (d : MachineData) :
    let moved := d.setAvxLegacyReg (.xmm .mm0) (d.regs.rbp.toBitVec.setWidth 128)
    let value := (moved.zmms.get (.xmm .mm0)).take 64
    (moved.setAvxLegacyReg (.xmm .mm0) (value ++ value)).zmms.get (.xmm .mm0) =
      d.regs.rbp.toBitVec ++ d.regs.rbp.toBitVec := by
  dsimp only
  rw [legacy_xmm0_set,legacy_moved_low]

theorem vex_store_effect (d : MachineData) (pc : Int64) (oldWord : Int)
    (hslot : Mem.loadInt d.dmem (d.regs.rcx.toBitVec+8#64) 16 = some oldWord) :
    (vectorInstruction ⟨5,.store128 (memory .rcx 8) .mm0⟩ ⟨d,pc⟩).All
      (fun t => t.data = { d with
        dmem := Mem.storeInt d.dmem (d.regs.rcx.toBitVec+8#64) 16 (d.zmms.get (.xmm .mm0)).toInt } ∧ t.pc = pc+5) := by
  simp [vectorInstruction,MachineData.setAvx,MachineData.storeAvx,base_address,
    Reg64s.get64,Effects.All,hslot,AvxWidth.bytes]

theorem legacy_store_effect (d : MachineData) (pc : Int64) (oldWord : Int)
    (hslot : Mem.loadInt d.dmem (d.regs.rcx.toBitVec+8#64) 16 = some oldWord) :
    (legacyVectorInstruction ⟨4,.store128 (memory .rcx 8) .mm0⟩ ⟨d,pc⟩).All
      (fun t => t.data = { d with
        dmem := Mem.storeInt d.dmem (d.regs.rcx.toBitVec+8#64) 16 (d.zmms.get (.xmm .mm0)).toInt } ∧ t.pc = pc+4) := by
  simp [legacyVectorInstruction,MachineData.setAvxLegacy,MachineData.storeAvx,base_address,
    Reg64s.get64,Effects.All,hslot,AvxWidth.bytes]

/-- A supported VEX fetch selects the existing VEX instruction effects. -/
theorem stepMixed_vex (s : MachineState) (decoded : VectorDecoded)
    (hprefix : s.data.dmem.get? s.pc.toBitVec = some 0xc4 ∨
      s.data.dmem.get? s.pc.toBitVec = some 0xc5)
    (hfetch : vectorFetch s.data.dmem s.pc = some decoded) :
    stepLegacyVectorUsing fetchF s = vectorInstruction decoded s := by
  have hlegacy : legacyVectorFetch s.data.dmem s.pc = none := by
    rcases hprefix with h4 | h5
    · exact legacy_fetch_nonprefix s.data.dmem s.pc 0xc4 h4 (by decide) (by decide)
    · exact legacy_fetch_nonprefix s.data.dmem s.pc 0xc5 h5 (by decide) (by decide)
  rw [stepLegacyVectorUsing_base fetchF s hlegacy]
  simp only [stepVectorUsing,hprefix,↓reduceIte]
  exact stepVector_vex s decoded hprefix hfetch

/-- The sixteen-byte header store preserves every selected disjoint byte. -/
theorem header_store_protected (owned : BitVec 64 → Prop) (d : MachineData)
    (hdisjoint : ∀ p, owned p → ∀ i, i < 16 →
      p ≠ d.regs.rcx.toBitVec+8#64+BitVec.ofNat 64 i) :
    ∀ p, owned p →
      (Mem.storeInt d.dmem (d.regs.rcx.toBitVec+8#64) 16 (d.zmms.get (.xmm .mm0)).toInt).get? p =
        d.dmem.get? p := by
  intro p hp
  exact Mem.get?_storeInt_of_ne d.dmem (d.regs.rcx.toBitVec+8#64) p 16
    (d.zmms.get (.xmm .mm0)).toInt (hdisjoint p hp)

end Mochi.Machine.Mmap
