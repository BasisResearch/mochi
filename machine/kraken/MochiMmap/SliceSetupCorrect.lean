import MochiMmap.SliceSetupEngine
import MochiMmap.U64Ready

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The actual mixed engine takes the zero-length return edge or prepares the
saved-header copy loop with exact counter and source registers. -/
theorem slice_vex_setup_correct (d : MachineData) (base : Int64)
    (hc : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8) :
    runsWith (stepLegacyVectorUsing fetchF)
      (base+(if d.regs.rbp.toBitVec=0#64 then 156 else 128))
      (fun t => t.data.dmem = d.dmem ∧ t.data.zmms = d.zmms ∧
        t.data.regs = if d.regs.rbp.toBitVec=0#64 then d.regs else
          { d.regs with rbx := 0, rdx := d.regs.r13+d.regs.r12 })
      7 ⟨d,base+90⟩ := by
  by_cases hz : d.regs.rbp.toBitVec=0#64
  · simp only [hz,↓reduceIte]
    apply runsWith_fuel_mono (n := 2) (by decide)
    refine slice_vex_setup_empty (stepLegacyVectorUsing fetchF) d base (base+156) 0 _
      (fun e pc hp hbytes => slice_vex_setup_scalar e base pc hp hbytes) hc ?_ hz ?_
    · intro pc hp
      have hlt : pc < 156 := by simp at hp; omega
      simpa only [show (.ofNat 156 : Int64)=156 by rfl] using before_offset base 156 pc (by decide) hlt
    · intro e hm hv hr
      simp only [runsWith,↓reduceIte]
      exact ⟨hm,hv,hr⟩
  · simp only [hz,↓reduceIte]
    refine slice_vex_setup_nonempty (stepLegacyVectorUsing fetchF) d base (base+128) 0 _
      (fun e pc hp hbytes => slice_vex_setup_scalar e base pc hp hbytes) hc ?_ hz hcounter ?_
    · intro pc hp
      have hlt : pc < 128 := by simp at hp; omega
      simpa only [show (.ofNat 128 : Int64)=128 by rfl] using before_offset base 128 pc (by decide) hlt
    · intro e hm hv hr
      simp only [runsWith,↓reduceIte]
      exact ⟨hm,hv,hr⟩

/-- The actual mixed engine takes the zero-length return edge or prepares the
saved-header copy loop with exact counter and source registers. -/
theorem slice_legacy_setup_correct (d : MachineData) (base : Int64)
    (hc : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8) :
    runsWith (stepLegacyVectorUsing fetchF)
      (base+(if d.regs.rbp.toBitVec=0#64 then 156 else 128))
      (fun t => t.data.dmem = d.dmem ∧ t.data.zmms = d.zmms ∧
        t.data.regs = if d.regs.rbp.toBitVec=0#64 then d.regs else
          { d.regs with rbx := 0, rdx := d.regs.r13+d.regs.r12 })
      7 ⟨d,base+89⟩ := by
  by_cases hz : d.regs.rbp.toBitVec=0#64
  · simp only [hz,↓reduceIte]
    apply runsWith_fuel_mono (n := 2) (by decide)
    refine slice_legacy_setup_empty (stepLegacyVectorUsing fetchF) d base (base+156) 0 _
      (fun e pc hp hbytes => slice_legacy_setup_scalar e base pc hp hbytes) hc ?_ hz ?_
    · intro pc hp
      have hlt : pc < 156 := by simp at hp; omega
      simpa only [show (.ofNat 156 : Int64)=156 by rfl] using before_offset base 156 pc (by decide) hlt
    · intro e hm hv hr
      simp only [runsWith,↓reduceIte]
      exact ⟨hm,hv,hr⟩
  · simp only [hz,↓reduceIte]
    refine slice_legacy_setup_nonempty (stepLegacyVectorUsing fetchF) d base (base+128) 0 _
      (fun e pc hp hbytes => slice_legacy_setup_scalar e base pc hp hbytes) hc ?_ hz hcounter ?_
    · intro pc hp
      have hlt : pc < 128 := by simp at hp; omega
      simpa only [show (.ofNat 128 : Int64)=128 by rfl] using before_offset base 128 pc (by decide) hlt
    · intro e hm hv hr
      simp only [runsWith,↓reduceIte]
      exact ⟨hm,hv,hr⟩

end Mochi.Machine.Mmap
