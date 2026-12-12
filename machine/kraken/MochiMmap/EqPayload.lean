import MochiMmap.EqBegin

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Prepare the three standard memcmp arguments from the remaining payload
suffix, using the actual mapped pointer loaded from the external object. -/
theorem eq_payload_prepare (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (payload : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base+.ofNat pc ≠ stop)
    (hne : d.regs.rax ≠ d.regs.rcx)
    (hmap : Mem.loadInt d.dmem d.regs.r10.toBitVec 8 = some payload.toNat)
    (cont : ∀ e : MachineData, WordFrame d e →
      e.regs.rdi.toBitVec = payload.toBitVec+d.regs.rdi.toBitVec →
      e.regs.rsi.toBitVec = d.regs.r9.toBitVec+d.regs.rax.toBitVec+24#64 →
      e.regs.rdx.toBitVec = d.regs.rcx.toBitVec-d.regs.rax.toBitVec →
      runsWith execute stop post fuel ⟨e,base+211⟩) :
    runsWith execute stop post (fuel+6) ⟨d,base+192⟩ := by
  refine runsWith_step (hexec.code _ 192 (by decide)) (hs 192 (by decide)) (eq_fetch_192 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 195 (by decide)) (hs 195 (by decide)) (eq_fetch_195 base hc) ?_
  simp_mmap_at
  have hzero : ¬d.regs.rax.toBitVec-d.regs.rcx.toBitVec = 0#64 := by
    rw [bv_sub_zero_nat]
    simp only [UInt64.toNat_toBitVec]
    exact fun h => hne (UInt64.toNat_inj.mp h)
  simp only [hzero, ↓reduceIte, Effects.All]
  refine runsWith_step (hexec.code _ 197 (by decide)) (hs 197 (by decide)) (eq_fetch_197 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 200 (by decide)) (hs 200 (by decide)) (eq_fetch_200 base hc) ?_
  simp_mmap_at
  simp [hmap, Effects.All]
  refine runsWith_step (hexec.code _ 203 (by decide)) (hs 203 (by decide)) (eq_fetch_203 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 208 (by decide)) (hs 208 (by decide)) (eq_fetch_208 base hc) ?_
  simp_mmap_at
  apply cont
  · constructor <;> rfl
  · simp [BitVec.add_comm]
  · simp [BitVec.add_comm]
  · rfl

/-- The completed header loop returns the C true value and restores the frame. -/
theorem eq_true_returns_exec (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base+.ofNat pc ≠ stop)
    (hret : Mem.loadInt d.dmem (d.regs.rsp+40).toBitVec 8 = some stop.toInt) :
    runsWith execute stop
      (U8Result { d with regs := { d.regs with rsp := d.regs.rsp+40 } } 1) 4
      ⟨d,base+179⟩ := by
  refine runsWith_step (hexec.code _ 179 (by decide)) (hs 179 (by decide)) (eq_fetch_179 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 184 (by decide)) (hs 184 (by decide)) (eq_fetch_184 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 188 (by decide)) (hs 188 (by decide)) (eq_fetch_188 base hc) ?_
  simp_mmap_at
  have hstack : Mem.loadInt d.dmem (40#64+d.regs.rsp.toBitVec) 8 = some stop.toInt := by
    simpa only [UInt64.toBitVec_add, show (40 : UInt64).toBitVec = 40#64 by rfl,
      BitVec.add_comm] using hret
  rw [hstack]
  simp [Effects.All, runsWith, U8Result, BitVec.add_comm]

end Mochi.Machine.Mmap
