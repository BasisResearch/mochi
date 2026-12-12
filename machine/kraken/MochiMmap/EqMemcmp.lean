import MochiMmap.EqMemcmpReturn

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem ByteReturn.callFrame (owned : BitVec 64 → Prop) (d : MachineData) (base : Int64)
    (value : UInt8) (t : MachineState)
    (hslot : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp.toBitVec-8#64)+BitVec.ofNat 64 j)
    (h : ByteReturn owned
      { eqCallData d base with regs := { (eqCallData d base).regs with
        rsp := (eqCallData d base).regs.rsp+48 } } value t) :
    ByteReturn owned { d with regs := { d.regs with rsp := d.regs.rsp+40 } } value t := by
  refine ⟨h.value, ?_, ?_, h.rbx, h.rbp, h.r12, h.r13, h.r14, h.r15⟩
  · intro p hp
    exact (h.memory p hp).trans (eqCallData.memory owned d base hslot p hp)
  · simpa only [eqCallData.returnStack] using h.stack

/-- The actual CALL, one supplied standard-libc summary, and the four compiled
suffix instructions produce the byte-range equality Boolean and caller frame. -/
theorem eq_memcmp_call (owned : BitVec 64 → Prop) (available : DataMem → Prop)
    (runtime : MachineState → Effects) (d : MachineData) (base entry stop : Int64)
    (a b c e : UInt8) (saved : Int) (left right : Nat → UInt8)
    (hexec : EqExecutor (withRuntimeUsing fetchD entry runtime) base)
    (hc : BytesAt d.dmem (base+211).toBitVec [0xe8,a,b,c,e])
    (ht : entry = base+216+rel32Offset a b c e)
    (hs : ∀ pc : Nat, 211 ≤ pc → pc < 226 → base+.ofNat pc ≠ stop)
    (hentry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some saved)
    (hdisjoint : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp.toBitVec-8#64)+BitVec.ofNat 64 j)
    (havailable : available (eqCallData d base).dmem)
    (halign : (eqCallData d base).regs.rsp.toNat % 16 = 8)
    (hcode : BytesAt (eqCallData d base).dmem (base+216).toBitVec eqSuffixBytes)
    (hownedCode : ∀ j, j < eqSuffixBytes.length → owned ((base+216).toBitVec+BitVec.ofNat 64 j))
    (hret : Mem.loadInt (eqCallData d base).dmem
      ((eqCallData d base).regs.rsp+48).toBitVec 8 = some stop.toInt)
    (hownedRet : ∀ j, j < 8 →
      owned (((eqCallData d base).regs.rsp+48).toBitVec+BitVec.ofNat 64 j))
    (hread : ∀ j, j < d.regs.rdx.toNat →
      Mem.loadInt (eqCallData d base).dmem (d.regs.rdi.toBitVec+BitVec.ofNat 64 j) 1 = some (left j).toNat ∧
      Mem.loadInt (eqCallData d base).dmem (d.regs.rsi.toBitVec+BitVec.ofNat 64 j) 1 = some (right j).toNat)
    (hcontract : MemcmpContract owned available entry runtime) :
    runsWith (withRuntimeUsing fetchD entry runtime) stop
      (ByteReturn owned { d with regs := { d.regs with rsp := d.regs.rsp+40 } }
        (decide (∀ j, j < d.regs.rdx.toNat → left j = right j)).toNat.toUInt8) 10
      ⟨d,base+211⟩ := by
  apply eq_call_continue (withRuntimeUsing fetchD entry runtime) d base entry stop a b c e saved
    9 _ hexec hc ht (hs 211 (by decide) (by decide)) hslot
  apply runsWith_summary hentry
  rw [withRuntimeUsing_call fetchD entry runtime ⟨eqCallData d base,entry⟩ rfl]
  obtain ⟨word,hword,hreturnPC⟩ := eqCallData.returnPC d base
  have hcall := hcontract (eqCallData d base) (base+216) word left right
    havailable halign hword hreturnPC hread
  apply effects_all_mono _ _ _ ?_ hcall
  intro result hr
  rcases result with ⟨r,pc⟩
  rcases hr with ⟨hpc,hr⟩
  dsimp only at hpc
  subst pc
  have hmem := hr.memory
  have hc' : BytesAt r.dmem (base+216).toBitVec eqSuffixBytes := by
    intro j hj
    exact (hmem _ (hownedCode j hj)).trans (hcode j hj)
  have hsp : r.regs.rsp.toBitVec = (eqCallData d base).regs.rsp.toBitVec+8 := hr.stack
  have haddr : (r.regs.rsp+40).toBitVec = ((eqCallData d base).regs.rsp+48).toBitVec := by
    simp [UInt64.toBitVec_add, hsp, BitVec.add_assoc]
  have hret' : Mem.loadInt r.dmem (r.regs.rsp+40).toBitVec 8 = some stop.toInt := by
    rw [haddr]
    exact (Mem.loadInt_congr (fun j hj => hmem _ (hownedRet j hj))).trans hret
  apply runsWith_post_mono (h := eq_memcmp_suffix (withRuntimeUsing fetchD entry runtime)
    owned (eqCallData d base) r base stop (∀ j, j < d.regs.rdx.toNat → left j = right j)
    hexec hr hc' (fun pc hlo hhi => hs pc (by omega) hhi) hret')
  intro t ht
  exact ByteReturn.callFrame owned d base _ t hdisjoint ht

end Mochi.Machine.Mmap
