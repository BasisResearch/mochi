import MochiMmap.EqHeaderLoop
import MochiMmap.EqSpec

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The nonempty equal-length guards initialise the byte counter and the
saved-header pointer before entering the proved comparison loop. -/
theorem eq_begin_loop (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hexec : EqExecutor execute base)
    (hc : BytesAt d.dmem base.toBitVec eqPrefixBytes)
    (hs : ∀ pc : Nat, pc < 211 → base+.ofNat pc ≠ stop)
    (htag : Mem.loadInt d.dmem (d.regs.r9.toBitVec+7#64) 1 = some 248)
    (hsize : Mem.loadInt d.dmem (d.regs.r9.toBitVec+8#64) 8 = some d.regs.rcx.toNat)
    (hnonempty : d.regs.rcx ≠ 0)
    (cont : ∀ e : MachineData, WordFrame d e →
      e.regs.r8 = d.regs.r8 → e.regs.r9 = d.regs.r9 → e.regs.r10 = d.regs.r10 →
      e.regs.rcx = d.regs.rcx → e.regs.rax = 0 →
      e.regs.rdx.toBitVec = d.regs.r10.toBitVec+d.regs.r8.toBitVec →
      runsWith execute stop post fuel ⟨e,base+144⟩) :
    runsWith execute stop post (fuel+13) ⟨d,base+90⟩ := by
  refine runsWith_step (hexec.code _ 90 (by decide)) (hs 90 (by decide)) (eq_fetch_90 base hc) ?_
  simp_mmap_at
  simp [htag, Effects.All]
  refine runsWith_step (hexec.code _ 95 (by decide)) (hs 95 (by decide)) (eq_fetch_95 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 101 (by decide)) (hs 101 (by decide)) (eq_fetch_101 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hexec.code _ 103 (by decide)) (hs 103 (by decide)) (eq_fetch_103 base hc) ?_
  simp_mmap_at
  simp [hsize, Effects.All]
  refine runsWith_step (hexec.code _ 107 (by decide)) (hs 107 (by decide)) (eq_fetch_107 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 109 (by decide)) (hs 109 (by decide)) (eq_fetch_109 base hc) ?_
  simp_mmap_at
  simp [-Bool.forall_bool, Effects.All]
  intro test_af
  refine runsWith_step (hexec.code _ 112 (by decide)) (hs 112 (by decide)) (eq_fetch_112 base hc) ?_
  simp_mmap_at
  have hzero : ¬d.regs.rcx.toBitVec = 0#64 := by
    intro h
    apply hnonempty
    exact UInt64.toBitVec_inj.mp h
  simp only [hzero, ↓reduceIte, Effects.All]
  refine runsWith_step (hexec.code _ 114 (by decide)) (hs 114 (by decide)) (eq_fetch_114 base hc) ?_
  simp_mmap_at
  simp [htag, Effects.All]
  refine runsWith_step (hexec.code _ 119 (by decide)) (hs 119 (by decide)) (eq_fetch_119 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 125 (by decide)) (hs 125 (by decide)) (eq_fetch_125 base hc) ?_
  simp_mmap_at
  intro clear_af
  refine runsWith_step (hexec.code _ 127 (by decide)) (hs 127 (by decide)) (eq_fetch_127 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 131 (by decide)) (hs 131 (by decide)) (eq_fetch_131 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hexec.code _ 133 (by decide)) (hs 133 (by decide)) (eq_fetch_133 base hc) ?_
  simp_mmap_at
  apply cont
  · constructor <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [BitVec.add_comm]

end Mochi.Machine.Mmap
