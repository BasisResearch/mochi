module

public import MochiMmap.U64Read

@[expose] public section
namespace Mochi.Machine.Mmap

/-- The scalar Nat conversion and return of an assembled word below 2^63. -/
theorem u64_small_returns_exec (execute : MachineState → Effects) (d : MachineData) (base stop : Int64)
    (hexec : U64Executor execute base)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (hv : d.regs.rdi.toNat < 2^63)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    runsWith execute stop (U8Result d (d.regs.rdi + d.regs.rdi + 1)) 8
      ⟨d, base + 106⟩ := by
  refine runsWith_step (hexec.code _ 106 (by decide)) (hs 106 (by decide)) (u64_fetch_106 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hexec.code _ 109 (by decide)) (hs 109 (by decide)) (u64_fetch_109 base hc) ?_
  simp_mmap_at
  have hsign : d.regs.rdi.toBitVec.msb = false := by
    simp [BitVec.msb_eq_decide, show ¬2^63 ≤ d.regs.rdi.toNat by omega]
  simp only [hsign, Bool.false_eq_true, ↓reduceIte, Effects.All]
  refine runsWith_step (hexec.code _ 115 (by decide)) (hs 115 (by decide)) (u64_fetch_115 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 120 (by decide)) (hs 120 (by decide)) (u64_fetch_120 base hc) ?_
  simp_mmap_at
  simp [hret, Effects.All, runsWith, U8Result]

theorem u64_small_returns (d : MachineData) (base stop : Int64)
    (hc : BytesAt d.dmem base.toBitVec u64Bytes)
    (hs : ∀ pc : Nat, pc < 134 → base + .ofNat pc ≠ stop)
    (hv : d.regs.rdi.toNat < 2^63)
    (hret : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some stop.toInt) :
    returnsWith fetchC stop (U8Result d (d.regs.rdi + d.regs.rdi + 1)) 8
      ⟨d, base + 106⟩ := by
  simpa only [runsWith_base] using
    u64_small_returns_exec (stepWith fetchC) d base stop (U64Executor.base base) hc hs hv hret

end Mochi.Machine.Mmap
