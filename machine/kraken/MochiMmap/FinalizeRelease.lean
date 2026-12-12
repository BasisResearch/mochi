import MochiMmap.FinalizeCorrect
import MochiMmap.ReleaseCall
import MochiMmap.CallSpill

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The complete nonempty finalizer body performs the actual munmap CALL,
restores the map pointer/stack and frees that exact map allocation. Every
represented payload byte remains revoked after the final free return. -/
theorem finalize_release_loaded (execute : MachineState → Effects)
    (owned resources : BitVec 64 → Prop) (unmapAvailable freeAvailable : MachineData → Prop)
    (freed : UInt64 → MachineState → Prop) (unmapRuntime freeRuntime : MachineState → Effects)
    (d : MachineData) (base unmapEntry freeEntry stop : Int64) (payload size : UInt64)
    (a b c z fa fb fc fz : UInt8) (oldCall oldSpill returnWord : Int)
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
    (hmap : d.regs.rdx = d.regs.rdi) (hsize : d.regs.rsi = size)
    (hpayload : Mem.loadInt d.dmem d.regs.rdi.toBitVec 8 = some payload.toNat)
    (hunmapAvailable : ∀ e : MachineData,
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
      9 ⟨d,base+24⟩ := by
  let sp := d.regs.rsp-24
  let prepareOwned : BitVec 64 → Prop := fun p => resources p ∨ ∃ j, j < 8 ∧
    p = sp.toBitVec-8#64+BitVec.ofNat 64 j
  let unmapOwned : BitVec 64 → Prop := fun p => resources p ∨ ∃ j, j < 8 ∧
    p = sp.toBitVec+8#64+BitVec.ofNat 64 j
  let freeOwned : BitVec 64 → Prop := fun p => owned p ∨ ∃ j, j < size.toNat ∧
    p = payload.toBitVec+BitVec.ofNat 64 j
  refine finalize_prepare_loaded execute prepareOwned d base stop payload oldSpill 6 _
    hprepareCode hcPrepare (fun j hj => Or.inl (hsubset _ (hprepareOwned j hj))) ?_
    (fun pc hp => hs pc (by simp at hp; omega)) hpayload hspill ?_
  · intro p hp j hj
    rcases hp with hp | ⟨i,hi,rfl⟩
    · exact hspillSeparate p hp j hj
    · exact call_spill_disjoint sp.toBitVec i j hi hj
  · intro e hmem _ hregs hprepareFrame
    have hspE : e.regs.rsp = sp := by rw [hregs]
    have hdiE : e.regs.rdi = payload := by rw [hregs]
    have hsiE : e.regs.rsi = size := by rw [hregs]; exact hsize
    have hframeE : ∀ p, resources p → e.dmem.get? p = d.dmem.get? p :=
      fun p hp => hprepareFrame p (Or.inl hp)
    have hcallDisjoint : ∀ p, unmapOwned p → ∀ j, j < 8 →
        p ≠ e.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j := by
      intro p hp j hj
      rw [hspE]
      rcases hp with hp | ⟨i,hi,rfl⟩
      · exact hcallSeparate p hp j hj
      · exact (call_spill_disjoint sp.toBitVec j i hj hi).symm
    have hcallFrame := nearCallData_memory unmapOwned e (base+41) hcallDisjoint
    have hcallSlot : Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8 = some oldCall := by
      rw [hspE,loadInt_frame _ 8 hprepareFrame (fun j hj => Or.inr ⟨j,hj,rfl⟩)]
      exact hslot
    obtain ⟨saved,hsaved,hvalue⟩ := stored_word d.dmem (sp.toBitVec+8#64) d.regs.rdx.toBitVec
    rw [←hmem] at hsaved
    have hspillCall : Mem.loadInt (nearCallData e (base+41)).dmem (sp.toBitVec+8#64) 8 = some saved :=
      (loadInt_frame _ 8 hcallFrame (fun j hj => Or.inr ⟨j,hj,rfl⟩)).trans hsaved
    have hcallAlign : (nearCallData e (base+41)).regs.rsp.toNat % 16 = 8 := by
      have hspCall : (nearCallData e (base+41)).regs.rsp = d.regs.rsp-32 := by
        apply UInt64.toBitVec_inj.mp
        simp only [nearCallData,eqCallData,hspE,sp,UInt64.toBitVec_sub,BitVec.sub_sub]
        rfl
      rw [hspCall,UInt64.toNat_sub]
      change ((2^64-32+d.regs.rsp.toNat) % 2^64) % 16 = 8
      rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
      simpa [Nat.add_mod] using halign
    have hcCallE : BytesAt e.dmem (base+36).toBitVec [0xe8,a,b,c,z] :=
      bytesAt_frame hframeE (by simpa using fun j hj => hsubset _ (hcallOwned j hj)) hcCall
    refine munmap_call_loaded execute unmapOwned unmapAvailable unmapRuntime e (base+36)
      unmapEntry stop a b c z oldCall 4 _ (hcallCode e hcCallE) ?_ hcCallE ?_
      (hs 36 (by decide)) hsUnmap hcallSlot ?_ ?_ ?_ hunmapContract ?_
    · simpa only [Int64.add_assoc,show (36+5:Int64)=41 by rfl] using hunmapRuntime (nearCallData e (base+41))
    · simpa only [Int64.add_assoc,show (36+5:Int64)=41 by rfl] using htCall
    · have havail : unmapAvailable (nearCallData e (base+41)) := by
        apply hunmapAvailable
        · intro p hp
          exact (hcallFrame p (Or.inl hp)).trans (hframeE p hp)
        · change e.regs.rsp-8 = _
          rw [hspE]
        · exact hdiE
        · exact hsiE
      simpa only [Int64.add_assoc,show (36+5:Int64)=41 by rfl] using havail
    · simpa only [Int64.add_assoc,show (36+5:Int64)=41 by rfl] using hcallAlign
    · intro p hp j hj
      rw [hsiE] at hj
      rw [hdiE]
      rcases hp with hp | ⟨i,hi,rfl⟩
      · exact hregionSeparate p hp j hj
      · exact (hregionSpill j hj i hi).symm
    · intro t hpc hreturn hremoved
      rcases t with ⟨r,pc⟩
      dsimp only at hpc
      simp only [Int64.add_assoc,show (36+5:Int64)=41 by rfl] at hpc hreturn
      subst pc
      have hspR : r.regs.rsp = sp := by
        apply UInt64.toBitVec_inj.mp
        have h := hreturn.stack
        change r.regs.rsp.toBitVec = (e.regs.rsp-8).toBitVec+8#64 at h
        rw [UInt64.toBitVec_sub] at h
        change r.regs.rsp.toBitVec = e.regs.rsp.toBitVec-8#64+8#64 at h
        simpa only [BitVec.sub_add_cancel,hspE] using h
      have hframeR : ∀ p, resources p → r.dmem.get? p = d.dmem.get? p := by
        intro p hp
        exact (hreturn.memory p (Or.inl hp)).trans ((hcallFrame p (Or.inl hp)).trans (hframeE p hp))
      have hspillR : Mem.loadInt r.dmem (r.regs.rsp.toBitVec+8#64) 8 = some saved := by
        rw [hspR,loadInt_frame _ 8 hreturn.memory (fun j hj => Or.inr ⟨j,hj,rfl⟩)]
        exact hspillCall
      have hRBX : r.regs.rbx = e.regs.rbx := hreturn.rbx
      have hRBP : r.regs.rbp = e.regs.rbp := hreturn.rbp
      have hR12 : r.regs.r12 = e.regs.r12 := hreturn.r12
      have hR13 : r.regs.r13 = e.regs.r13 := hreturn.r13
      have hR14 : r.regs.r14 = e.regs.r14 := hreturn.r14
      have hR15 : r.regs.r15 = e.regs.r15 := hreturn.r15
      refine finalize_reload_loaded execute r base stop saved 2 _ hreloadCode
        (bytesAt_frame hframeR (fun j hj => hsubset _ (hreloadOwned j hj)) hcReload) (fun pc hp => hs pc (by simp at hp; omega)) hspillR ?_
      intro f hfmem _ hfregs
      have hptr : f.regs.rdi = d.regs.rdi := by
        rw [hfregs]
        apply UInt64.toBitVec_inj.mp
        simpa only [hmap] using hvalue
      have hspF : f.regs.rsp = d.regs.rsp := by
        rw [hfregs,hspR]
        apply UInt64.toBitVec_inj.mp
        simp only [sp,UInt64.toBitVec_add,UInt64.toBitVec_sub,
          show (24:UInt64).toBitVec=24#64 by rfl,BitVec.sub_add_cancel]
      have hframeF : ∀ p, resources p → f.dmem.get? p = d.dmem.get? p := by
        simpa only [hfmem] using hframeR
      have hslotF : Mem.loadInt f.dmem f.regs.rsp.toBitVec 8 = some returnWord := by
        rw [hspF,loadInt_frame _ 8 hframeF (fun j hj => hsubset _ (hreturnOwned j hj))]
        exact hreturnWord
      have hcTailF : BytesAt f.dmem (base+50).toBitVec [0xe9,fa,fb,fc,fz] :=
        bytesAt_frame hframeF (by simpa using fun j hj => hsubset _ (htailOwned j hj)) hcTail
      have hnoneF (j : Nat) (hj : j < size.toNat) :
          f.dmem.get? (payload.toBitVec+BitVec.ofNat 64 j) = none := by
        have hnone := hremoved j (by simpa only [hsiE] using hj)
        simpa only [hfmem,hdiE] using hnone
      apply runsWith_post_mono (h := free_tail_loaded execute freeOwned freeAvailable freed freeRuntime
        f (base+50) freeEntry stop fa fb fc fz returnWord (htailCode f hcTailF) (hfreeRuntime f)
        hcTailF (by simpa only [Int64.add_assoc,show (50+5:Int64)=55 by rfl] using htTail)
        (hs 50 (by decide)) hsFree (hfreeAvailable f hframeF hnoneF hspF hptr) (by simpa only [hspF] using halign)
        hslotF hreturnValue hfreeContract)
      intro result hfree
      refine ⟨⟨hfree.1.value,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
      · intro p hp
        exact (hfree.1.memory p (Or.inl hp)).trans (hframeF p (hsubset p hp))
      · simpa only [hspF] using hfree.1.stack
      · exact hfree.1.rbx.trans (by rw [hfregs,hRBX,hregs])
      · exact hfree.1.rbp.trans (by rw [hfregs,hRBP,hregs])
      · exact hfree.1.r12.trans (by rw [hfregs,hR12,hregs])
      · exact hfree.1.r13.trans (by rw [hfregs,hR13,hregs])
      · exact hfree.1.r14.trans (by rw [hfregs,hR14,hregs])
      · exact hfree.1.r15.trans (by rw [hfregs,hR15,hregs])
      · simpa only [hptr] using hfree.2
      · intro j hj
        exact (hfree.1.memory _ (Or.inr ⟨j,hj,rfl⟩)).trans (hnoneF j hj)

end Mochi.Machine.Mmap
