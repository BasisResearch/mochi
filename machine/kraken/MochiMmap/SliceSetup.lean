import MochiMmap.SliceSetupFetch
import MochiMmap.EqBegin

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The vex build's nonempty guard initializes the copy counter and saved
source address, then executes the alignment instructions to the loop. -/
theorem slice_vex_setup_nonempty (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [90,93,95,98,103,106,117] →
      BytesAt e.dmem (base+90).toBitVec sliceVexSetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hs : ∀ pc : Nat, pc ∈ [90,93,95,98,103,106,117] → base+.ofNat pc ≠ stop)
    (hnonempty : d.regs.rbp.toBitVec ≠ 0#64)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (cont : ∀ e : MachineData, e.dmem = d.dmem → e.zmms = d.zmms →
      e.regs = { d.regs with rbx := 0, rdx := d.regs.r13+d.regs.r12 } →
      runsWith execute stop post fuel ⟨e,base+128⟩) :
    runsWith execute stop post (fuel+7) ⟨d,base+90⟩ := by
  refine runsWith_step (hcode _ 90 (by decide) hc) (hs 90 (by decide)) (slice_vex_setup_fetch_90 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 93 (by decide) hc) (hs 93 (by decide)) (slice_vex_setup_fetch_93 base hc) ?_
  simp_mmap_at
  simp only [hnonempty,↓reduceIte,Effects.All]
  refine runsWith_step (hcode _ 95 (by decide) hc) (hs 95 (by decide)) (slice_vex_setup_fetch_95 base hc) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64,hcounter]
  refine runsWith_step (hcode _ 98 (by decide) hc) (hs 98 (by decide)) (slice_vex_setup_fetch_98 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 103 (by decide) hc) (hs 103 (by decide)) (slice_vex_setup_fetch_103 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 106 (by decide) hc) (hs 106 (by decide)) (slice_vex_setup_fetch_106 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 117 (by decide) hc) (hs 117 (by decide)) (slice_vex_setup_fetch_117 base hc) ?_
  simp_mmap_at
  apply cont
  all_goals rfl

/-- The vex build's zero-length guard reaches the return block in two
instructions with every register and memory byte preserved. -/
theorem slice_vex_setup_empty (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [90,93,95,98,103,106,117] →
      BytesAt e.dmem (base+90).toBitVec sliceVexSetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hs : ∀ pc : Nat, pc ∈ [90,93,95,98,103,106,117] → base+.ofNat pc ≠ stop)
    (hzero : d.regs.rbp.toBitVec = 0#64)
    (cont : ∀ e : MachineData, e.dmem = d.dmem → e.zmms = d.zmms → e.regs = d.regs →
      runsWith execute stop post fuel ⟨e,base+156⟩) :
    runsWith execute stop post (fuel+2) ⟨d,base+90⟩ := by
  refine runsWith_step (hcode _ 90 (by decide) hc) (hs 90 (by decide)) (slice_vex_setup_fetch_90 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 93 (by decide) hc) (hs 93 (by decide)) (slice_vex_setup_fetch_93 base hc) ?_
  simp_mmap_at
  simp only [hzero,↓reduceIte,Effects.All]
  apply cont
  all_goals rfl

/-- The legacy build's nonempty guard initializes the copy counter and saved
source address, then executes the alignment instructions to the loop. -/
theorem slice_legacy_setup_nonempty (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [89,92,94,97,102,106,117] →
      BytesAt e.dmem (base+89).toBitVec sliceLegacySetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hs : ∀ pc : Nat, pc ∈ [89,92,94,97,102,106,117] → base+.ofNat pc ≠ stop)
    (hnonempty : d.regs.rbp.toBitVec ≠ 0#64)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (cont : ∀ e : MachineData, e.dmem = d.dmem → e.zmms = d.zmms →
      e.regs = { d.regs with rbx := 0, rdx := d.regs.r13+d.regs.r12 } →
      runsWith execute stop post fuel ⟨e,base+128⟩) :
    runsWith execute stop post (fuel+7) ⟨d,base+89⟩ := by
  refine runsWith_step (hcode _ 89 (by decide) hc) (hs 89 (by decide)) (slice_legacy_setup_fetch_89 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 92 (by decide) hc) (hs 92 (by decide)) (slice_legacy_setup_fetch_92 base hc) ?_
  simp_mmap_at
  simp only [hnonempty,↓reduceIte,Effects.All]
  refine runsWith_step (hcode _ 94 (by decide) hc) (hs 94 (by decide)) (slice_legacy_setup_fetch_94 base hc) ?_
  simp_mmap_at
  simp only [Reg64s.get_low_W8,Reg64s.get64,hcounter]
  refine runsWith_step (hcode _ 97 (by decide) hc) (hs 97 (by decide)) (slice_legacy_setup_fetch_97 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 102 (by decide) hc) (hs 102 (by decide)) (slice_legacy_setup_fetch_102 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 106 (by decide) hc) (hs 106 (by decide)) (slice_legacy_setup_fetch_106 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 117 (by decide) hc) (hs 117 (by decide)) (slice_legacy_setup_fetch_117 base hc) ?_
  simp_mmap_at
  apply cont
  all_goals rfl

/-- The legacy build's zero-length guard reaches the return block in two
instructions with every register and memory byte preserved. -/
theorem slice_legacy_setup_empty (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [89,92,94,97,102,106,117] →
      BytesAt e.dmem (base+89).toBitVec sliceLegacySetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hs : ∀ pc : Nat, pc ∈ [89,92,94,97,102,106,117] → base+.ofNat pc ≠ stop)
    (hzero : d.regs.rbp.toBitVec = 0#64)
    (cont : ∀ e : MachineData, e.dmem = d.dmem → e.zmms = d.zmms → e.regs = d.regs →
      runsWith execute stop post fuel ⟨e,base+156⟩) :
    runsWith execute stop post (fuel+2) ⟨d,base+89⟩ := by
  refine runsWith_step (hcode _ 89 (by decide) hc) (hs 89 (by decide)) (slice_legacy_setup_fetch_89 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 92 (by decide) hc) (hs 92 (by decide)) (slice_legacy_setup_fetch_92 base hc) ?_
  simp_mmap_at
  simp only [hzero,↓reduceIte,Effects.All]
  apply cont
  all_goals rfl

end Mochi.Machine.Mmap
