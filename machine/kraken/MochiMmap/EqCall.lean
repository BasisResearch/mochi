import MochiMmap.EqExecutor
import MochiMmap.Rel32

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def eqCallData (d : MachineData) (base : Int64) : MachineData :=
  { d with
    regs := { d.regs with rsp := d.regs.rsp-8 }
    dmem := Mem.storeInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 (base+216).toBitVec.toInt }

theorem eq_call_continue (execute : MachineState → Effects) (d : MachineData)
    (base entry stop : Int64) (a b c e : UInt8) (saved : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem (base+211).toBitVec [0xe8,a,b,c,e])
    (ht : entry = base+216+rel32Offset a b c e)
    (hs : base+211 ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some saved)
    (cont : runsWith execute stop post fuel ⟨eqCallData d base,entry⟩) :
    runsWith execute stop post (fuel+1) ⟨d,base+211⟩ := by
  refine runsWith_step (hexec.code _ 211 (by decide)) hs
    (rel32_call_fetch (base+211) a b c e hc) ?_
  simp_mmap_at
  simp only [RelRegOrMem.interp, ConstExpr.interp, MachineData.store, Effects.All,
    Width.bytesv]
  simp only [Width.bytes, show BitVec.ofNat 64 8 = 8#64 by rfl, hslot, Effects.All,
    Int64.ofBitVec_toBitVec, show (211+5 : Int64) = 216 by rfl]
  have hb : base.toBitVec+211#64+5#64 = (base+216).toBitVec := by
    simp [Int64.toBitVec_add, BitVec.add_assoc]
  simpa only [eqCallData, hb, ht] using cont

/-- CALL writes the complete return address into its eight-byte stack slot. -/
theorem eqCallData.returnPC (d : MachineData) (base : Int64) :
    ∃ word : Int,
      Mem.loadInt (eqCallData d base).dmem (eqCallData d base).regs.rsp.toBitVec 8 = some word ∧
      BitVec.ofInt 64 word = (base+216).toBitVec := by
  refine ⟨Int.ofBytes (Int.toBytes 8 (base+216).toBitVec.toInt), ?_, ?_⟩
  · simpa only [eqCallData, UInt64.toBitVec_sub, show (8 : UInt64).toBitVec = 8#64 by rfl] using
      Mem.loadInt_storeInt d.dmem (d.regs.rsp.toBitVec-8#64) 8
        (base+216).toBitVec.toInt (by decide)
  · exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl (base+216).toBitVec

/-- Every caller-owned byte disjoint from the pushed return slot survives CALL. -/
theorem eqCallData.memory (owned : BitVec 64 → Prop) (d : MachineData) (base : Int64)
    (hslot : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp.toBitVec-8#64)+BitVec.ofNat 64 j) :
    ∀ p, owned p → (eqCallData d base).dmem.get? p = d.dmem.get? p := by
  intro p hp
  exact Mem.get?_storeInt_of_ne d.dmem (d.regs.rsp.toBitVec-8#64) p 8
    (base+216).toBitVec.toInt (hslot p hp)

/-- Libc's popped return word and the shim's reservation restore this stack. -/
theorem eqCallData.returnStack (d : MachineData) (base : Int64) :
    ((eqCallData d base).regs.rsp+48).toBitVec = (d.regs.rsp+40).toBitVec := by
  change (d.regs.rsp.toBitVec-8#64)+48#64 = d.regs.rsp.toBitVec+40#64
  calc
    _ = ((d.regs.rsp.toBitVec-8#64)+8#64)+40#64 := by rw [BitVec.add_assoc]; rfl
    _ = _ := by rw [BitVec.sub_add_cancel]

end Mochi.Machine.Mmap
