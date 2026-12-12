import MochiMmap.EqReturn

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem eq_false_fetch_376 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+376).toBitVec eqFalseBytes) :
    fetchD mem (base+376) = some ⟨2, regular .W32 (.xor (reg .rax .W32) (operand .rax .W32))⟩ := by
  simpa [fetchD] using fetchWith_of_loaded_at decodeD hc 0 (by decide) (by rfl)

theorem eq_false_fetch_378 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+376).toBitVec eqFalseBytes) :
    fetchD mem (base+378) = some ⟨5, .branch none (base+184)⟩ := by
  have h : fetchD mem ((base+376)+2) = some ⟨5, .branch none (base+184)⟩ := by
    apply fetchWith_of_loaded_at decodeD hc 2 (by decide)
    change some (⟨5, .branch none (((base+376)+2)+5+(-199))⟩ : Decoded) = _
    simp [Int64.add_assoc]
  simpa only [Int64.add_assoc, show (376 : Int64)+2 = 378 by rfl] using h

/-- The header-byte mismatch block restores the caller frame and returns false. -/
theorem eq_false_returns (d : MachineData) (base stop : Int64)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hf : BytesAt d.dmem (base+376).toBitVec eqFalseBytes)
    (hs : ∀ pc : Nat, pc < 383 → base+.ofNat pc ≠ stop)
    (hret : Mem.loadInt d.dmem (d.regs.rsp+40).toBitVec 8 = some stop.toInt) :
    returnsWith fetchD stop
      (U8Result { d with regs := { d.regs with rsp := d.regs.rsp+40 } } 0) 8
      ⟨d,base+376⟩ := by
  refine returnsWith_step (hs 376 (by decide)) (eq_false_fetch_376 base hf) ?_
  simp_mmap_at
  intro af
  refine returnsWith_step (hs 378 (by decide)) (eq_false_fetch_378 base hf) ?_
  simp_mmap_at
  refine returnsWith_step (hs 184 (by decide)) (eq_fetch_184 base hc) ?_
  simp_mmap_at
  refine returnsWith_step (hs 188 (by decide)) (eq_fetch_188 base hc) ?_
  simp_mmap_at
  have hstack : Mem.loadInt d.dmem (40#64+d.regs.rsp.toBitVec) 8 = some stop.toInt := by
    simpa only [UInt64.toBitVec_add, show (40 : UInt64).toBitVec = 40#64 by rfl,
      BitVec.add_comm] using hret
  rw [hstack]
  simp [Effects.All, returnsWith, U8Result, BitVec.add_comm]

end Mochi.Machine.Mmap
