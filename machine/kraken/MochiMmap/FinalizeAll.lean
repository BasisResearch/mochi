import MochiMmap.FinalizeRelease

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The complete finalizer releases its exact map allocation and revokes every
represented mapped byte, with the original caller frame, in both size branches. -/
theorem finalize_all_loaded (execute : MachineState → Effects)
    (owned resources : BitVec 64 → Prop) (unmapAvailable freeAvailable : MachineData → Prop)
    (freed : UInt64 → MachineState → Prop) (unmapRuntime freeRuntime : MachineState → Effects)
    (d : MachineData) (base unmapEntry freeEntry stop : Int64) (payload size : UInt64)
    (a b c z fa fb fc fz ea eb ec ez : UInt8) (oldCall oldSpill returnWord : Int)
    (hprefixCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [0,4,8,11,14] →
      BytesAt e.dmem base.toBitVec finalizePrefixBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hemptyCode : ∀ e : MachineData, BytesAt e.dmem (base+16).toBitVec [0xe9,ea,eb,ec,ez] →
      execute ⟨e,base+16⟩ = stepWith fetchF ⟨e,base+16⟩)
    (hprepareCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [24,28,31] →
      BytesAt e.dmem (base+24).toBitVec finalizePrepareBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hcallCode : ∀ e : MachineData, BytesAt e.dmem (base+36).toBitVec [0xe8,a,b,c,z] →
      execute ⟨e,base+36⟩ = stepWith fetchF ⟨e,base+36⟩)
    (hunmapRuntime : ∀ e : MachineData, execute ⟨e,unmapEntry⟩ = unmapRuntime ⟨e,unmapEntry⟩)
    (hreloadCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [41,46] →
      BytesAt e.dmem (base+41).toBitVec finalizeReloadBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (htailCode : ∀ e : MachineData, BytesAt e.dmem (base+50).toBitVec [0xe9,fa,fb,fc,fz] →
      execute ⟨e,base+50⟩ = stepWith fetchF ⟨e,base+50⟩)
    (hfreeRuntime : ∀ e : MachineData, execute ⟨e,freeEntry⟩ = freeRuntime ⟨e,freeEntry⟩)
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
    runsWith execute stop
      (fun t => ByteReturn owned d t.data.regs.rax.toUInt8 t ∧ freed d.regs.rdi t ∧
        ∀ j, j < size.toNat → t.data.dmem.get? (payload.toBitVec+BitVec.ofNat 64 j) = none)
      14 ⟨d,base⟩ := by
  refine finalize_prefix_loaded execute d base stop size 9 _ hprefixCode hcPrefix
    (fun pc hp => hs pc (by simp at hp; omega)) hsizeWord ?_
  intro e hmem hvec hregs
  have hf : WordFrame d e := by
    refine ⟨hmem,hvec,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hregs]
  have hdi : e.regs.rdi = d.regs.rdi := by rw [hregs]
  have hsp : e.regs.rsp = d.regs.rsp := by rw [hregs]
  by_cases hz : size.toBitVec = 0#64
  · simp only [hz,↓reduceIte]
    have hzero : size.toNat = 0 := by
      have h := congrArg BitVec.toNat hz
      simpa only [UInt64.toNat_toBitVec,BitVec.toNat_zero] using h
    have hnone (j : Nat) (hj : j < size.toNat) :
        e.dmem.get? (payload.toBitVec+BitVec.ofNat 64 j) = none := by omega
    have hframe : ∀ p, resources p → e.dmem.get? p = d.dmem.get? p := by
      intro p _
      rw [hmem]
    have hcEmptyE : BytesAt e.dmem (base+16).toBitVec [0xe9,ea,eb,ec,ez] := by
      simpa only [hmem] using hcEmpty
    apply runsWith_fuel_mono (n := 2) (by decide)
    apply runsWith_post_mono (h := free_tail_loaded execute
      (fun p => owned p ∨ ∃ j, j < size.toNat ∧ p = payload.toBitVec+BitVec.ofNat 64 j)
      freeAvailable freed freeRuntime e (base+16) freeEntry stop ea eb ec ez returnWord
      (hemptyCode e hcEmptyE) (hfreeRuntime e) hcEmptyE
      (by simpa only [Int64.add_assoc,show (16+5:Int64)=21 by rfl] using htEmpty)
      (hs 16 (by decide)) hsFree (hfreeAvailable e hframe hnone hsp hdi)
      (by simpa only [hsp] using halign) (by simpa only [hsp,hmem] using hreturnWord)
      hreturnValue hfreeContract)
    intro result hr
    have hcaller : ByteReturn owned e result.data.regs.rax.toUInt8 result :=
      ⟨hr.1.value,fun p hp => hr.1.memory p (Or.inl hp),hr.1.stack,
        hr.1.rbx,hr.1.rbp,hr.1.r12,hr.1.r13,hr.1.r14,hr.1.r15⟩
    exact ⟨hcaller.frame hf,by simpa only [hdi] using hr.2,by omega⟩
  · simp only [hz,↓reduceIte]
    apply runsWith_post_mono (h := finalize_release_loaded execute owned resources unmapAvailable freeAvailable
      freed unmapRuntime freeRuntime e base unmapEntry freeEntry stop payload size a b c z fa fb fc fz
      oldCall oldSpill returnWord hprepareCode hcallCode hunmapRuntime hreloadCode htailCode hfreeRuntime
      (by simpa only [hmem] using hcPrepare) (by simpa only [hmem] using hcCall)
      (by simpa only [hmem] using hcReload) (by simpa only [hmem] using hcTail) htCall htTail
      hs hsUnmap hsFree hprepareOwned hcallOwned hreloadOwned htailOwned
      (by simpa only [hsp] using hreturnOwned) hsubset
      (by simpa only [hsp] using hcallSeparate) (by simpa only [hsp] using hspillSeparate)
      hregionSeparate (by simpa only [hsp] using hregionSpill)
      (by simpa only [hsp,hmem] using hslot) (by simpa only [hsp,hmem] using hspill)
      (by simpa only [hsp,hmem] using hreturnWord) hreturnValue (by simpa only [hsp] using halign)
      (by rw [hregs]) (by rw [hregs]) (by simpa only [hdi,hmem] using hpayload)
      (by
        intro f hframe hspF hdiF hsiF
        exact hunmapAvailable hz f (by simpa only [hmem] using hframe)
          (by simpa only [hsp] using hspF) hdiF hsiF)
      (by
        intro f hframe hnone hspF hdiF
        exact hfreeAvailable f (by simpa only [hmem] using hframe) hnone
          (by simpa only [hsp] using hspF) (hdiF.trans hdi))
      (by simpa only [hsp] using hunmapContract) hfreeContract)
    intro result hr
    exact ⟨hr.1.frame hf,by simpa only [hdi] using hr.2.1,hr.2.2⟩

end Mochi.Machine.Mmap
