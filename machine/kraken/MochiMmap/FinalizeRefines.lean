import MochiMmap.FinalizeAll

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Complete fetched finalizer correctness under the explicit Linux unmap
and allocator release contracts, preserving the original System V caller. -/
theorem finalize_refines
    (owned resources : BitVec 64 → Prop) (unmapAvailable freeAvailable : MachineData → Prop)
    (freed : UInt64 → MachineState → Prop) (unmapRuntime freeRuntime : MachineState → Effects)
    (d : MachineData) (base unmapEntry freeEntry stop : Int64) (payload size : UInt64)
    (a b c z fa fb fc fz ea eb ec ez : UInt8) (oldCall oldSpill returnWord : Int)
    (hcPrefix : BytesAt d.dmem base.toBitVec finalizePrefixBytes)
    (hcEmpty : BytesAt d.dmem (base+16).toBitVec [0xe9,ea,eb,ec,ez])
    (htEmpty : freeEntry = base+21+rel32Offset ea eb ec ez)
    (hcPrepare : BytesAt d.dmem (base+24).toBitVec finalizePrepareBytes)
    (hcCall : BytesAt d.dmem (base+36).toBitVec [0xe8,a,b,c,z])
    (hcReload : BytesAt d.dmem (base+41).toBitVec finalizeReloadBytes)
    (hcTail : BytesAt d.dmem (base+50).toBitVec [0xe9,fa,fb,fc,fz])
    (htCall : unmapEntry = base+41+rel32Offset a b c z)
    (htTail : freeEntry = base+55+rel32Offset fa fb fc fz)
    (hs : ∀ pc : Nat, pc < 55 → base+.ofNat pc ≠ stop)
    (hsUnmap : unmapEntry ≠ stop) (hsFree : freeEntry ≠ stop)
    (hUnmapOutside : ∀ pc : Nat, pc < 55 → base+.ofNat pc ≠ unmapEntry)
    (hFreeOutside : ∀ pc : Nat, pc < 55 → base+.ofNat pc ≠ freeEntry)
    (hDistinct : unmapEntry ≠ freeEntry)
    (hprepareOwned : ∀ j, j < finalizePrepareBytes.length → owned ((base+24).toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((base+36).toBitVec+BitVec.ofNat 64 j))
    (hreloadOwned : ∀ j, j < finalizeReloadBytes.length → owned ((base+41).toBitVec+BitVec.ofNat 64 j))
    (htailOwned : ∀ j, j < 5 → owned ((base+50).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < 8 → owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 j))
    (hsubset : ∀ p, owned p → resources p)
    (hcallSeparate : ∀ p, resources p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp-24).toBitVec-8#64+BitVec.ofNat 64 j)
    (hspillSeparate : ∀ p, resources p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp-24).toBitVec+8#64+BitVec.ofNat 64 j)
    (hregionSeparate : ∀ p, resources p → ∀ j, j < size.toNat →
      p ≠ payload.toBitVec+BitVec.ofNat 64 j)
    (hregionSpill : ∀ j, j < size.toNat → ∀ i, i < 8 →
      payload.toBitVec+BitVec.ofNat 64 j ≠ (d.regs.rsp-24).toBitVec+8#64+BitVec.ofNat 64 i)
    (hslot : Mem.loadInt d.dmem ((d.regs.rsp-24).toBitVec-8#64) 8 = some oldCall)
    (hspill : Mem.loadInt d.dmem ((d.regs.rsp-24).toBitVec+8#64) 8 = some oldSpill)
    (hreturnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some returnWord)
    (hreturnValue : BitVec.ofInt 64 returnWord = stop.toBitVec)
    (halign : d.regs.rsp.toNat % 16 = 8)
    (hsizeWord : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8 = some size.toNat)
    (hpayload : Mem.loadInt d.dmem d.regs.rdi.toBitVec 8 = some payload.toNat)
    (hunmapAvailable : size.toBitVec ≠ 0#64 → ∀ e : MachineData,
      (∀ p, resources p → e.dmem.get? p = d.dmem.get? p) →
      e.regs.rsp = d.regs.rsp-24-8 →
      e.regs.rdi = payload → e.regs.rsi = size → unmapAvailable e)
    (hfreeAvailable : ∀ e : MachineData,
      (∀ p, resources p → e.dmem.get? p = d.dmem.get? p) →
      (∀ j, j < size.toNat → e.dmem.get? (payload.toBitVec+BitVec.ofNat 64 j) = none) →
      e.regs.rsp = d.regs.rsp →
      e.regs.rdi = d.regs.rdi → freeAvailable e)
    (hunmapContract : MunmapContract
      (fun p => resources p ∨ ∃ j, j < 8 ∧ p = (d.regs.rsp-24).toBitVec+8#64+BitVec.ofNat 64 j)
      unmapAvailable unmapEntry unmapRuntime)
    (hfreeContract : FreeContract
      (fun p => owned p ∨ ∃ j, j < size.toNat ∧ p = payload.toBitVec+BitVec.ofNat 64 j)
      freeAvailable freed freeEntry freeRuntime) :
    runsWith (runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) unmapEntry unmapRuntime) freeEntry freeRuntime) stop
      (fun t => ByteReturn owned d t.data.regs.rax.toUInt8 t ∧ freed d.regs.rdi t ∧
        ∀ j, j < size.toNat → t.data.dmem.get? (payload.toBitVec+BitVec.ofNat 64 j) = none)
      14 ⟨d,base⟩ := by
  let execute := runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) unmapEntry unmapRuntime)
    freeEntry freeRuntime
  have hdispatch (e : MachineData) (pc : Nat) (hp : pc < 55) :
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩ := by
    change runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) unmapEntry unmapRuntime)
      freeEntry freeRuntime _ = _
    rw [runtimeEngine_code _ freeEntry freeRuntime _ (hFreeOutside pc hp)]
    exact runtimeEngine_code _ unmapEntry unmapRuntime _ (hUnmapOutside pc hp)
  have htailScalar (e : MachineData) (pc : Int64) (x y z w : UInt8)
      (hc : BytesAt e.dmem pc.toBitVec [0xe9,x,y,z,w]) :
      stepLegacyVectorUsing fetchF ⟨e,pc⟩ = stepWith fetchF ⟨e,pc⟩ := by
    have hfirst : e.dmem.get? pc.toBitVec = some 0xe9 := by
      simpa only [BitVec.add_zero,List.getElem!_cons_zero] using hc 0 (by simp)
    exact stepLegacy_nonprefix fetchF ⟨e,pc⟩ 0xe9 hfirst
      (by decide) (by decide) (by decide) (by decide)
  have hcallScalar (e : MachineData) (pc : Int64) (x y z w : UInt8)
      (hc : BytesAt e.dmem pc.toBitVec [0xe8,x,y,z,w]) :
      stepLegacyVectorUsing fetchF ⟨e,pc⟩ = stepWith fetchF ⟨e,pc⟩ := by
    have hfirst : e.dmem.get? pc.toBitVec = some 0xe8 := by
      simpa only [BitVec.add_zero,List.getElem!_cons_zero] using hc 0 (by simp)
    exact stepLegacy_nonprefix fetchF ⟨e,pc⟩ 0xe8 hfirst
      (by decide) (by decide) (by decide) (by decide)
  refine finalize_all_loaded execute owned resources unmapAvailable freeAvailable freed unmapRuntime freeRuntime
    d base unmapEntry freeEntry stop payload size a b c z fa fb fc fz ea eb ec ez oldCall oldSpill returnWord
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcPrefix hcEmpty htEmpty hcPrepare hcCall hcReload hcTail htCall htTail hs hsUnmap
    hsFree hprepareOwned hcallOwned hreloadOwned htailOwned hreturnOwned hsubset hcallSeparate hspillSeparate
    hregionSeparate hregionSpill hslot hspill hreturnWord hreturnValue halign hsizeWord hpayload
    hunmapAvailable hfreeAvailable hunmapContract hfreeContract
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact finalize_prefix_scalar e base pc hp hc
  · intro e hc
    have he := hdispatch e 16 (by decide)
    change execute ⟨e,base+16⟩ = stepLegacyVectorUsing fetchF ⟨e,base+16⟩ at he
    rw [he]
    exact htailScalar e (base+16) ea eb ec ez hc
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact finalize_prepare_scalar e base pc hp hc
  · intro e hc
    have he := hdispatch e 36 (by decide)
    change execute ⟨e,base+36⟩ = stepLegacyVectorUsing fetchF ⟨e,base+36⟩ at he
    rw [he]
    exact hcallScalar e (base+36) a b c z hc
  · intro e
    change runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) unmapEntry unmapRuntime)
      freeEntry freeRuntime _ = _
    rw [runtimeEngine_code _ freeEntry freeRuntime ⟨e,unmapEntry⟩ hDistinct]
    exact runtimeEngine_call _ unmapEntry unmapRuntime ⟨e,unmapEntry⟩ rfl
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact finalize_reload_scalar e base pc hp hc
  · intro e hc
    have he := hdispatch e 50 (by decide)
    change execute ⟨e,base+50⟩ = stepLegacyVectorUsing fetchF ⟨e,base+50⟩ at he
    rw [he]
    exact htailScalar e (base+50) fa fb fc fz hc
  · intro e
    exact runtimeEngine_call _ freeEntry freeRuntime ⟨e,freeEntry⟩ rfl

end Mochi.Machine.Mmap
