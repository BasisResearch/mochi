import MochiMmap.EqExecutor
import MochiMmap.EqCases
import MochiMmap.ByteReturn

namespace Mochi.Machine.Mmap
open Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem eq_suffix_fetch_216 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+216).toBitVec eqSuffixBytes) :
    fetchD mem (base+216) = some ⟨2, regular .W32 (.test (reg .rax .W32) (operand .rax .W32))⟩ := by
  simpa [fetchD] using fetchWith_of_loaded_at decodeD hc 0 (by decide) (by rfl)

theorem eq_suffix_fetch_218 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+216).toBitVec eqSuffixBytes) :
    fetchD mem (base+218) = some ⟨3, regular .W8 (.setcc .z (reg .rax .W8))⟩ := by
  simpa [fetchD, Int64.add_assoc] using fetchWith_of_loaded_at decodeD hc 2 (by decide) (by rfl)

theorem eq_suffix_fetch_221 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+216).toBitVec eqSuffixBytes) :
    fetchD mem (base+221) = some ⟨4, regular .W64 (.add (reg .rsp .W64) (immediate 40))⟩ := by
  simpa [fetchD, Int64.add_assoc] using fetchWith_of_loaded_at decodeD hc 5 (by decide) (by rfl)

theorem eq_suffix_fetch_225 {mem : DataMem} (base : Int64)
    (hc : BytesAt mem (base+216).toBitVec eqSuffixBytes) :
    fetchD mem (base+225) = some ⟨1, regular .W64 .ret⟩ := by
  simpa [fetchD, Int64.add_assoc] using fetchWith_of_loaded_at decodeD hc 9 (by decide) (by rfl)

theorem lowByte_replace (x : BitVec 64) (v : BitVec 8) :
    ({ toBitVec := x.replaceLow v } : UInt64).toUInt8.toBitVec = v := by
  change (x.replaceLow v).take 8 = v
  exact BitVec.take_replaceLow_8 x v

theorem eq_suffix_returns_exec (execute : MachineState → Effects) (owned : BitVec 64 → Prop) (d : MachineData) (base stop : Int64)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem (base+216).toBitVec eqSuffixBytes)
    (hs : ∀ pc : Nat, 216 ≤ pc → pc < 226 → base+.ofNat pc ≠ stop)
    (hret : Mem.loadInt d.dmem (d.regs.rsp+40).toBitVec 8 = some stop.toInt) :
    runsWith execute stop
      (ByteReturn owned { d with regs := { d.regs with rsp := d.regs.rsp+40 } }
        (if d.regs.rax.toBitVec.take 32 = 0#32 then 1 else 0)) 8 ⟨d,base+216⟩ := by
  refine runsWith_step (hexec.code _ 216 (by decide)) (hs 216 (by decide) (by decide)) (eq_suffix_fetch_216 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hexec.code _ 218 (by decide)) (hs 218 (by decide) (by decide)) (eq_suffix_fetch_218 base hc) ?_
  simp_mmap_at
  simp only [Reg64s.set_low_W8, Reg64s.set64]
  refine runsWith_step (hexec.code _ 221 (by decide)) (hs 221 (by decide) (by decide)) (eq_suffix_fetch_221 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 225 (by decide)) (hs 225 (by decide) (by decide)) (eq_suffix_fetch_225 base hc) ?_
  simp_mmap_at
  have hstack : Mem.loadInt d.dmem (40#64+d.regs.rsp.toBitVec) 8 = some stop.toInt := by
    simpa only [UInt64.toBitVec_add, show (40 : UInt64).toBitVec = 40#64 by rfl,
      BitVec.add_comm] using hret
  rw [hstack]
  simp [Effects.All, runsWith]
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · apply UInt8.toBitVec_inj.mp
    rw [lowByte_replace]
    by_cases hz : d.regs.rax.toBitVec.take 32 = 0#32
    · simp [hz]
    · have hb : (d.regs.rax.toBitVec.take 32 == 0#32) = false := beq_eq_false_iff_ne.mpr hz
      simp [hz, hb]
  · intro p _
    rfl
  · simp [BitVec.add_comm]

theorem eq_suffix_returns (owned : BitVec 64 → Prop) (d : MachineData) (base stop : Int64)
    (hc : BytesAt d.dmem (base+216).toBitVec eqSuffixBytes)
    (hs : ∀ pc : Nat, 216 ≤ pc → pc < 226 → base+.ofNat pc ≠ stop)
    (hret : Mem.loadInt d.dmem (d.regs.rsp+40).toBitVec 8 = some stop.toInt) :
    returnsWith fetchD stop
      (ByteReturn owned { d with regs := { d.regs with rsp := d.regs.rsp+40 } }
        (if d.regs.rax.toBitVec.take 32 = 0#32 then 1 else 0)) 8 ⟨d,base+216⟩ := by
  simpa only [runsWith_base] using
    eq_suffix_returns_exec (stepWith fetchD) owned d base stop (EqExecutor.base base) hc hs hret


end Mochi.Machine.Mmap
