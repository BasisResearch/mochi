import MochiMmap.RipCode
import MochiMmap.Lea
import MochiMmap.InitCode
import MochiMmap.InitAddress
import MochiMmap.EqClamp

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The real entry reserves the aligned call stack and passes both linked
callbacks to the class-registration routine. -/
theorem init_prepare_relocated (execute : MachineState → Effects) (d : MachineData)
    (base foreachEntry finalizerEntry stop : Int64)
    (fa fb fc fd za zb zc zd : UInt8) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [0,4,8,15] →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hcPrefix : BytesAt d.dmem base.toBitVec initPrefixBytes)
    (hcForeach : BytesAt d.dmem (base+8).toBitVec [0x48,0x8d,0x35,fa,fb,fc,fd])
    (hcFinalizer : BytesAt d.dmem (base+15).toBitVec [0x48,0x8d,0x3d,za,zb,zc,zd])
    (htForeach : foreachEntry = base+15+rel32Offset fa fb fc fd)
    (htFinalizer : finalizerEntry = base+22+rel32Offset za zb zc zd)
    (hs : ∀ pc : Nat, pc ∈ [0,4,8,15] → base+.ofNat pc ≠ stop)
    (cont : ∀ e : MachineData, e.dmem = d.dmem → e.zmms = d.zmms →
      e.regs = { d.regs with
        rsp := d.regs.rsp-8
        rsi := .ofBitVec foreachEntry.toBitVec
        rdi := .ofBitVec finalizerEntry.toBitVec } →
      runsWith execute stop post fuel ⟨e,base+22⟩) :
    runsWith execute stop post (fuel+4) ⟨d,base⟩ := by
  have h0 : base ≠ stop := by simpa using hs 0 (by decide)
  have hc0 : execute ⟨d,base⟩ = stepWith fetchF ⟨d,base⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide)
  refine runsWith_step hc0 h0 (by simpa using init_fetch_0 base hcPrefix) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 4 (by decide)) (hs 4 (by decide)) (init_fetch_4 base hcPrefix) ?_
  simp_mmap_at
  simp only [show (4+4 : Int64)=8 by decide]
  refine runsWith_step (hcode _ 8 (by decide)) (hs 8 (by decide))
    (rip_lea_rsi_fetch (base+8) fa fb fc fd hcForeach) ?_
  simp only [Encoding.plain]
  rw [lea64_all]
  simp only [show (.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (8+7 : Int64)=15 by decide]
  refine runsWith_step (hcode _ 15 (by decide)) (hs 15 (by decide))
    (by
      change fetchF d.dmem (base+15) = _
      exact rip_lea_rdi_fetch (base+15) za zb zc zd hcFinalizer) ?_
  simp only [Encoding.plain]
  rw [lea64_all]
  simp only [show (.ofNat 7 : Int64)=7 by rfl,Int64.add_assoc,
    show (15+7 : Int64)=22 by decide]
  apply cont
  · rfl
  · rfl
  · simp only [MachineData.setReg,Reg64s.set,Reg64s.set64,rip_address,
      BitVec.setWidth_eq,htForeach,htFinalizer,Int64.add_assoc]


/-- The real entry reserves the aligned call stack and passes both linked
callbacks to the class-registration routine. -/
theorem init_prepare_callbacks (execute : MachineState → Effects) (d : MachineData)
    (base foreachEntry finalizerEntry stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [0,4,8,15] →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hcPrefix : BytesAt d.dmem base.toBitVec initPrefixBytes)
    (hcForeach : BytesAt d.dmem (base+8).toBitVec initForeachBytes)
    (hcFinalizer : BytesAt d.dmem (base+15).toBitVec initFinalizerBytes)
    (htForeach : foreachEntry = base+15+(-31))
    (htFinalizer : finalizerEntry = base+22+26)
    (hs : ∀ pc : Nat, pc ∈ [0,4,8,15] → base+.ofNat pc ≠ stop)
    (cont : ∀ e : MachineData, e.dmem = d.dmem → e.zmms = d.zmms →
      e.regs = { d.regs with
        rsp := d.regs.rsp-8
        rsi := .ofBitVec foreachEntry.toBitVec
        rdi := .ofBitVec finalizerEntry.toBitVec } →
      runsWith execute stop post fuel ⟨e,base+22⟩) :
    runsWith execute stop post (fuel+4) ⟨d,base⟩ := by
  have hforeach : rel32Offset 0xe1 0xff 0xff 0xff = (-31 : Int64) := by decide
  have hfinalizer : rel32Offset 0x1a 0 0 0 = (26 : Int64) := by decide
  apply init_prepare_relocated execute d base foreachEntry finalizerEntry stop
    0xe1 0xff 0xff 0xff 0x1a 0 0 0 fuel post hcode hcPrefix hcForeach hcFinalizer
    ?_ ?_ hs cont
  · simpa only [hforeach] using htForeach
  · simpa only [hfinalizer] using htFinalizer

end Mochi.Machine.Mmap
