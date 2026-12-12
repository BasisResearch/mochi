import MochiMmap.EqCall
import MochiMmap.LegacyVectorReject

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The existing CALL state with a caller-selected return PC. -/
def nearCallData (d : MachineData) (returnPC : Int64) : MachineData :=
  eqCallData d (returnPC-216)

theorem nearCallData_eq (d : MachineData) (base : Int64) :
    nearCallData d (base+216) = eqCallData d base := by
  simp only [nearCallData,Int64.add_sub_cancel]

theorem near_call_continue (execute : MachineState → Effects) (d : MachineData)
    (pc entry stop : Int64) (a b c e : UInt8) (saved : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith fetchF ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,e])
    (ht : entry = pc+5+rel32Offset a b c e) (hs : pc ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some saved)
    (cont : runsWith execute stop post fuel ⟨nearCallData d (pc+5),entry⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hs (rel32_call_fetchF pc a b c e hc) ?_
  simp_mmap_at
  simp only [RelRegOrMem.interp,ConstExpr.interp,MachineData.store,Effects.All,Width.bytesv]
  simp only [Width.bytes,hslot,Effects.All,
    Int64.ofBitVec_toBitVec]
  have hb : pc.toBitVec+5#64 = (pc+5).toBitVec := by rw [Int64.toBitVec_add]; rfl
  have hr : (pc+5-216)+216 = pc+5 := by simp only [Int64.sub_add_cancel]
  simpa only [nearCallData,eqCallData,hr,hb,ht] using cont

theorem nearCallData_returnPC (d : MachineData) (returnPC : Int64) :
    ∃ word : Int, Mem.loadInt (nearCallData d returnPC).dmem
      (nearCallData d returnPC).regs.rsp.toBitVec 8 = some word ∧
      BitVec.ofInt 64 word = returnPC.toBitVec := by
  simpa only [nearCallData,Int64.sub_add_cancel] using eqCallData.returnPC d (returnPC-216)

theorem nearCallData_memory (owned : BitVec 64 → Prop) (d : MachineData) (returnPC : Int64)
    (hslot : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j) :
    ∀ p, owned p → (nearCallData d returnPC).dmem.get? p = d.dmem.get? p := by
  exact eqCallData.memory owned d (returnPC-216) hslot

/-- An actual E8 instruction uses the scalar effects in the mixed engine. -/
theorem near_call_concrete (d : MachineData) (pc entry stop : Int64)
    (a b c e : UInt8) (saved : Int) (fuel : Nat) (post : MachineState → Prop)
    (hc : BytesAt d.dmem pc.toBitVec [0xe8,a,b,c,e])
    (ht : entry = pc+5+rel32Offset a b c e) (hs : pc ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some saved)
    (cont : runsWith (stepLegacyVectorUsing fetchF) stop post fuel
      ⟨nearCallData d (pc+5),entry⟩) :
    runsWith (stepLegacyVectorUsing fetchF) stop post (fuel+1) ⟨d,pc⟩ := by
  have hfirst := hc 0 (by simp)
  simp only [List.getElem!_cons_zero,BitVec.add_zero] at hfirst
  exact near_call_continue (stepLegacyVectorUsing fetchF) d pc entry stop a b c e saved fuel post
    (stepLegacy_nonprefix fetchF ⟨d,pc⟩ 0xe8 hfirst (by decide) (by decide) (by decide) (by decide))
    hc ht hs hslot cont

end Mochi.Machine.Mmap
