import MochiMmap.FinalizeCode
import MochiMmap.Stack
import MochiMmap.EqClamp

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The real finalizer loads the complete size and selects the empty free
tail or nonempty unmap path, preserving the original map pointer in RDX. -/
theorem finalize_prefix_loaded (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (size : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [0,4,8,11,14] →
      BytesAt e.dmem base.toBitVec finalizePrefixBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem base.toBitVec finalizePrefixBytes)
    (hs : ∀ pc : Nat, pc ∈ [0,4,8,11,14] → base+.ofNat pc ≠ stop)
    (hsize : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8 = some size.toNat)
    (cont : ∀ e : MachineData, e.dmem = d.dmem → e.zmms = d.zmms →
      e.regs = { d.regs with rsi := size, rdx := d.regs.rdi } →
      runsWith execute stop post fuel
        ⟨e,if size.toBitVec = 0#64 then base+16 else base+24⟩) :
    runsWith execute stop post (fuel+5) ⟨d,base⟩ := by
  have h0 : base ≠ stop := by simpa using hs 0 (by decide)
  have hc0 : execute ⟨d,base⟩ = stepWith fetchF ⟨d,base⟩ := by
    simpa only [show (.ofNat 0 : Int64)=0 by rfl,Int64.add_zero] using hcode d 0 (by decide) hc
  refine runsWith_step hc0 h0 (by simpa using finalize_fetch_0 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 4 (by decide) hc) (hs 4 (by decide)) (finalize_fetch_4 base hc) ?_
  simp_mmap_at
  simp [hsize,Effects.All]
  refine runsWith_step (hcode _ 8 (by decide) hc) (hs 8 (by decide)) (finalize_fetch_8 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 11 (by decide) hc) (hs 11 (by decide)) (finalize_fetch_11 base hc) ?_
  simp_mmap_at
  intro af
  refine runsWith_step (hcode _ 14 (by decide) hc) (hs 14 (by decide)) (finalize_fetch_14 base hc) ?_
  simp_mmap_at
  by_cases hz : size.toBitVec = 0#64
  · simp only [hz,↓reduceIte,Effects.All] at cont ⊢
    apply cont
    all_goals rfl
  · simp only [hz,↓reduceIte,Effects.All] at cont ⊢
    apply cont
    all_goals rfl

/-- The three actual nonempty preparation instructions reserve the stack,
load the mapped address and save the full map pointer around munmap. -/
theorem finalize_prepare_loaded (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d : MachineData) (base stop : Int64)
    (payload : UInt64) (oldSpill : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [24,28,31] →
      BytesAt e.dmem (base+24).toBitVec finalizePrepareBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+24).toBitVec finalizePrepareBytes)
    (howned : ∀ j, j < finalizePrepareBytes.length → owned ((base+24).toBitVec+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp-24).toBitVec+8#64+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc ∈ [24,28,31] → base+.ofNat pc ≠ stop)
    (hpayload : Mem.loadInt d.dmem d.regs.rdi.toBitVec 8 = some payload.toNat)
    (hspill : Mem.loadInt d.dmem ((d.regs.rsp-24).toBitVec+8#64) 8 = some oldSpill)
    (cont : ∀ e : MachineData,
      e.dmem = Mem.storeInt d.dmem ((d.regs.rsp-24).toBitVec+8#64) 8 d.regs.rdx.toBitVec.toInt →
      e.zmms = d.zmms → e.regs = { d.regs with rsp := d.regs.rsp-24, rdi := payload } →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      runsWith execute stop post fuel ⟨e,base+36⟩) :
    runsWith execute stop post (fuel+3) ⟨d,base+24⟩ := by
  have hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-24#64+8#64) 8 = some oldSpill := by
    simpa only [UInt64.toBitVec_sub,show (24:UInt64).toBitVec=24#64 by rfl] using hspill
  have hframe : ∀ p, owned p →
      (Mem.storeInt d.dmem ((d.regs.rsp-24).toBitVec+8#64) 8 d.regs.rdx.toBitVec.toInt).get? p =
        d.dmem.get? p := by
    intro p hp
    exact Mem.get?_storeInt_of_ne _ _ _ _ _ (hdisjoint p hp)
  refine runsWith_step (hcode _ 24 (by decide) hc) (hs 24 (by decide)) (finalize_fetch_24 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 28 (by decide) hc) (hs 28 (by decide)) (finalize_fetch_28 base hc) ?_
  simp_mmap_at
  simp [hpayload,Effects.All]
  refine runsWith_step (hcode _ 31 (by decide) hc) (hs 31 (by decide)) (finalize_fetch_31 base hc) ?_
  simp_mmap_at
  simp [MachineData.store,hslot,Effects.All]
  apply cont
  · simp only [UInt64.toBitVec_sub]
    rfl
  · rfl
  · rfl
  · simpa only [UInt64.toBitVec_sub,show (24:UInt64).toBitVec=24#64 by rfl] using hframe

/-- The two actual post-munmap instructions restore every map-pointer bit and
the full original caller stack before the final free tail call. -/
theorem finalize_reload_loaded (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (saved : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [41,46] →
      BytesAt e.dmem (base+41).toBitVec finalizeReloadBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+41).toBitVec finalizeReloadBytes)
    (hs : ∀ pc : Nat, pc ∈ [41,46] → base+.ofNat pc ≠ stop)
    (hspill : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 = some saved)
    (cont : ∀ e : MachineData, e.dmem = d.dmem → e.zmms = d.zmms →
      e.regs = { d.regs with rdi := .ofBitVec (BitVec.ofInt 64 saved), rsp := d.regs.rsp+24 } →
      runsWith execute stop post fuel ⟨e,base+50⟩) :
    runsWith execute stop post (fuel+2) ⟨d,base+41⟩ := by
  refine runsWith_step (hcode _ 41 (by decide) hc) (hs 41 (by decide)) (finalize_fetch_41 base hc) ?_
  simp_mmap_at
  simp [hspill,Effects.All]
  refine runsWith_step (hcode _ 46 (by decide) hc) (hs 46 (by decide)) (finalize_fetch_46 base hc) ?_
  simp_mmap_at
  apply cont
  · rfl
  · rfl
  · have hcomm : (24:UInt64)+d.regs.rsp = d.regs.rsp+24 := by
      apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_add]
      exact BitVec.add_comm _ _
    simpa only [hcomm]

end Mochi.Machine.Mmap
