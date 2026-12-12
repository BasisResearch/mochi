import MochiMmap.FinalizeEngine

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The fetched mixed engine selects the exact finalizer branch in five real
instructions, with the complete map pointer and size in the outgoing registers. -/
theorem finalize_prefix_correct (d : MachineData) (base : Int64) (size : UInt64)
    (hc : BytesAt d.dmem base.toBitVec finalizePrefixBytes)
    (hsize : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8 = some size.toNat) :
    runsWith (stepLegacyVectorUsing fetchF)
      (if size.toBitVec = 0#64 then base+16 else base+24)
      (fun t => t.data.dmem = d.dmem ∧ t.data.zmms = d.zmms ∧
        t.data.regs = { d.regs with rsi := size, rdx := d.regs.rdi })
      5 ⟨d,base⟩ := by
  refine finalize_prefix_loaded (stepLegacyVectorUsing fetchF) d base
    (if size.toBitVec = 0#64 then base+16 else base+24) size 0 _
    (fun e pc hp hc => finalize_prefix_scalar e base pc hp hc) hc ?_ hsize ?_
  · intro pc hp
    have hlt : pc < 16 := by simp at hp; omega
    by_cases hz : size.toBitVec = 0#64
    · simp only [hz,↓reduceIte]
      simpa only [show (.ofNat 16 : Int64)=16 by rfl] using
        before_offset base 16 pc (by decide) hlt
    · simp only [hz,↓reduceIte]
      simpa only [show (.ofNat 24 : Int64)=24 by rfl] using
        before_offset base 24 pc (by decide) (by omega)
  · intro e hm hv hr
    simp only [runsWith,↓reduceIte]
    exact ⟨hm,hv,hr⟩

/-- The fetched nonempty preparation preserves the caller-selected bytes and
spills every map-pointer bit before the actual munmap CALL. -/
theorem finalize_prepare_correct (owned : BitVec 64 → Prop) (d : MachineData)
    (base : Int64) (payload : UInt64) (oldSpill : Int)
    (hc : BytesAt d.dmem (base+24).toBitVec finalizePrepareBytes)
    (howned : ∀ j, j < finalizePrepareBytes.length → owned ((base+24).toBitVec+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp-24).toBitVec+8#64+BitVec.ofNat 64 j)
    (hpayload : Mem.loadInt d.dmem d.regs.rdi.toBitVec 8 = some payload.toNat)
    (hspill : Mem.loadInt d.dmem ((d.regs.rsp-24).toBitVec+8#64) 8 = some oldSpill) :
    runsWith (stepLegacyVectorUsing fetchF) (base+36)
      (fun t => t.data.dmem = Mem.storeInt d.dmem
          ((d.regs.rsp-24).toBitVec+8#64) 8 d.regs.rdx.toBitVec.toInt ∧
        t.data.zmms = d.zmms ∧
        t.data.regs = { d.regs with rsp := d.regs.rsp-24, rdi := payload } ∧
        ∀ p, owned p → t.data.dmem.get? p = d.dmem.get? p)
      3 ⟨d,base+24⟩ := by
  refine finalize_prepare_loaded (stepLegacyVectorUsing fetchF) owned d base (base+36)
    payload oldSpill 0 _ (fun e pc hp hc => finalize_prepare_scalar e base pc hp hc)
    hc howned hdisjoint ?_ hpayload hspill ?_
  · intro pc hp
    have hlt : pc < 36 := by simp at hp; omega
    simpa only [show (.ofNat 36 : Int64)=36 by rfl] using
      before_offset base 36 pc (by decide) hlt
  · intro e hm hv hr hf
    simp only [runsWith,↓reduceIte]
    exact ⟨hm,hv,hr,hf⟩

/-- The fetched reload restores the full saved map pointer and original stack
in two instructions before the finalizer's actual free tail jump. -/
theorem finalize_reload_correct (d : MachineData) (base : Int64) (saved : Int)
    (hc : BytesAt d.dmem (base+41).toBitVec finalizeReloadBytes)
    (hspill : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 = some saved) :
    runsWith (stepLegacyVectorUsing fetchF) (base+50)
      (fun t => t.data.dmem = d.dmem ∧ t.data.zmms = d.zmms ∧
        t.data.regs = { d.regs with
          rdi := .ofBitVec (BitVec.ofInt 64 saved)
          rsp := d.regs.rsp+24 })
      2 ⟨d,base+41⟩ := by
  refine finalize_reload_loaded (stepLegacyVectorUsing fetchF) d base (base+50) saved 0 _
    (fun e pc hp hc => finalize_reload_scalar e base pc hp hc) hc ?_ hspill ?_
  · intro pc hp
    have hlt : pc < 50 := by simp at hp; omega
    simpa only [show (.ofNat 50 : Int64)=50 by rfl] using
      before_offset base 50 pc (by decide) hlt
  · intro e hm hv hr
    simp only [runsWith,↓reduceIte]
    exact ⟨hm,hv,hr⟩

end Mochi.Machine.Mmap
