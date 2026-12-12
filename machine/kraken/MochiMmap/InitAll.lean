import MochiMmap.RuntimeEngine
import MochiMmap.InitPrepare
import MochiMmap.InitPublish
import MochiMmap.ClassCall

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The complete initializer executes its real entry, registration CALL,
global publication and return under the explicit standard-runtime contract. -/
theorem init_all_loaded (execute : MachineState → Effects)
    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8) (oldCall oldSlot word : Int)
    (hcode : ∀ e : MachineData, ∀ off : Nat, off < 39 →
      execute ⟨e,base+.ofNat off⟩ = stepWith fetchF ⟨e,base+.ofNat off⟩)
    (hruntime : ∀ e : MachineData, execute ⟨e,entry⟩ = runtime ⟨e,entry⟩)
    (hcPrefix : BytesAt d.dmem base.toBitVec initPrefixBytes)
    (hcForeach : BytesAt d.dmem (base+8).toBitVec [0x48,0x8d,0x35,fa,fb,fc,fd])
    (hcFinalizer : BytesAt d.dmem (base+15).toBitVec [0x48,0x8d,0x3d,za,zb,zc,zd])
    (hcCall : BytesAt d.dmem (base+22).toBitVec [0xe8,ca,cb,cc,cd])
    (hcStore : BytesAt d.dmem (base+27).toBitVec [0x48,0x89,0x05,sa,sb,sc,sd])
    (hcReturn : BytesAt d.dmem (base+34).toBitVec initReturnBytes)
    (htForeach : foreachEntry = base+15+rel32Offset fa fb fc fd)
    (htFinalizer : finalizerEntry = base+22+rel32Offset za zb zc zd)
    (htCall : entry = base+27+rel32Offset ca cb cc cd)
    (htSlot : slot = base+34+rel32Offset sa sb sc sd)
    (hs : ∀ off : Nat, off < 39 → base+.ofNat off ≠ stop) (hsEntry : entry ≠ stop)
    (hcaller : ∀ p, callerOwned p → preserved p)
    (hresources : ∀ p, (preserved p ∨ ∃ j, j < 8 ∧ p = slot.toBitVec+BitVec.ofNat 64 j) → preResources p)
    (hcallSeparate : ∀ p, preResources p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp-16).toBitVec+BitVec.ofNat 64 j)
    (hslotSeparate : ∀ p, preserved p → ∀ j, j < 8 → p ≠ slot.toBitVec+BitVec.ofNat 64 j)
    (hstoreOwned : ∀ j, j < 7 → preserved ((base+27).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < initReturnBytes.length → preserved ((base+34).toBitVec+BitVec.ofNat 64 j))
    (hwordOwned : ∀ j, j < 8 → preserved (d.regs.rsp.toBitVec+BitVec.ofNat 64 j))
    (hcallWord : Mem.loadInt d.dmem (d.regs.rsp-16).toBitVec 8 = some oldCall)
    (hslotWord : Mem.loadInt d.dmem slot.toBitVec 8 = some oldSlot)
    (hword : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word)
    (hreturn : BitVec.ofInt 64 word = stop.toBitVec) (halign : d.regs.rsp.toNat % 16 = 8)
    (havailable : ∀ e : MachineData,
      (∀ p, preResources p → e.dmem.get? p = d.dmem.get? p) →
      e.regs.rsp = d.regs.rsp-16 → e.regs.rdi = finalizerEntry.toUInt64 →
      e.regs.rsi = foreachEntry.toUInt64 → available e)
    (hcontract : RegisterClassContract
      (fun p => preserved p ∨ ∃ j, j < 8 ∧ p = slot.toBitVec+BitVec.ofNat 64 j)
      available entry runtime) :
    runsWith execute stop
      (fun t => ∃ classPointer : UInt64,
        ByteReturn callerOwned d classPointer.toUInt8 t ∧ t.data.regs.rax = classPointer ∧
        Mem.loadInt t.data.dmem slot.toBitVec 8 = some classPointer.toNat ∧
        ExternalClassMemory t.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64)
      9 ⟨d,base⟩ := by
  let registryOwned : BitVec 64 → Prop :=
    fun p => preserved p ∨ ∃ j, j < 8 ∧ p = slot.toBitVec+BitVec.ofNat 64 j
  refine init_prepare_relocated execute d base foreachEntry finalizerEntry stop
    fa fb fc fd za zb zc zd 5 _
    (fun e off ho => hcode e off (by simp at ho; omega))
    hcPrefix hcForeach hcFinalizer htForeach htFinalizer
    (fun off ho => hs off (by simp at ho; omega)) ?_
  intro e hmem hzmms hregs
  have hprefixFrame : WordFrame { d with regs := { d.regs with rsp := d.regs.rsp-8 } } e := by
    constructor
    · exact hmem
    · exact hzmms
    all_goals simp only [hregs]
  let call := nearCallData e ((base+22)+5)
  have hspCall : call.regs.rsp = d.regs.rsp-16 := by
    apply UInt64.toBitVec_inj.mp
    simp only [call,nearCallData,eqCallData,hprefixFrame.stack,UInt64.toBitVec_sub,BitVec.sub_sub]
    rfl
  have haddrCall : e.regs.rsp.toBitVec-8#64 = (d.regs.rsp-16).toBitVec := by
    change call.regs.rsp.toBitVec = _
    rw [hspCall]
  have hframeCall : ∀ p, preResources p → call.dmem.get? p = e.dmem.get? p := by
    apply nearCallData_memory preResources e ((base+22)+5)
    intro p hp j hj
    rw [haddrCall]
    exact hcallSeparate p hp j hj
  have hframeInitial : ∀ p, preResources p → call.dmem.get? p = d.dmem.get? p := by
    intro p hp
    simpa only [hmem] using hframeCall p hp
  have hargFinalizer : call.regs.rdi = finalizerEntry.toUInt64 := by
    change e.regs.rdi = _
    simp only [hregs,UInt64.ofBitVec_int64ToBitVec]
  have hargForeach : call.regs.rsi = foreachEntry.toUInt64 := by
    change e.regs.rsi = _
    simp only [hregs,UInt64.ofBitVec_int64ToBitVec]
  have hcallAvailable : available call :=
    havailable call hframeInitial hspCall hargFinalizer hargForeach
  have hcallAlign : call.regs.rsp.toNat % 16 = 8 := by
    rw [hspCall,UInt64.toNat_sub]
    change ((2^64-16+d.regs.rsp.toNat) % 2^64) % 16 = 8
    rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
    simpa [Nat.add_mod] using halign
  have hcallWordE : Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8 = some oldCall := by
    rw [haddrCall,hmem]
    exact hcallWord
  have hcCallE : BytesAt e.dmem (base+22).toBitVec [0xe8,ca,cb,cc,cd] := by
    simpa only [hmem] using hcCall
  have htCallE : entry = (base+22)+5+rel32Offset ca cb cc cd := by
    simpa only [Int64.add_assoc,show (22+5 : Int64)=27 by decide] using htCall
  refine register_class_call_loaded execute registryOwned available runtime e (base+22) entry stop
    ca cb cc cd oldCall 3 _ (hcode _ 22 (by decide)) (hruntime call)
    hcCallE htCallE (hs 22 (by decide)) hsEntry hcallWordE hcallAvailable hcallAlign hcontract ?_
  intro t hpc hregistered
  have hpc27 : t.pc = base+27 := by
    simpa only [Int64.add_assoc,show (22+5 : Int64)=27 by decide] using hpc
  rcases t with ⟨r,retPC⟩
  change retPC = base+27 at hpc27
  subst retPC
  have hrsp : r.regs.rsp = e.regs.rsp := by
    apply UInt64.toBitVec_inj.mp
    have hstack := hregistered.frame.stack
    change r.regs.rsp.toBitVec = (e.regs.rsp.toBitVec-8#64)+8#64 at hstack
    exact hstack.trans (BitVec.sub_add_cancel _ _)
  have hrsp8 : r.regs.rsp+8 = d.regs.rsp := by
    rw [hrsp,hprefixFrame.stack,UInt64.sub_add_cancel]
  have hframeR : ∀ p, registryOwned p → r.dmem.get? p = d.dmem.get? p := by
    intro p hp
    exact (hregistered.frame.memory p hp).trans (hframeInitial p (hresources p hp))
  have hclassR : ExternalClassMemory r.dmem r.regs.rax finalizerEntry.toUInt64 foreachEntry.toUInt64 := by
    have hk := hregistered.klass
    change ExternalClassMemory r.dmem r.regs.rax call.regs.rdi call.regs.rsi at hk
    simpa only [hargFinalizer,hargForeach] using hk
  let publicationOwned : BitVec 64 → Prop :=
    fun p => preserved p ∨ ∃ j, j < 16 ∧ p = r.regs.rax.toBitVec+BitVec.ofNat 64 j
  have hcStoreR : BytesAt r.dmem (base+27).toBitVec [0x48,0x89,0x05,sa,sb,sc,sd] := by
    apply bytesAt_frame hframeR ?_ hcStore
    intro j hj
    exact Or.inl (hstoreOwned j (by simpa using hj))
  have hcReturnR : BytesAt r.dmem (base+34).toBitVec initReturnBytes :=
    bytesAt_frame hframeR (fun j hj => Or.inl (hreturnOwned j hj)) hcReturn
  have hslotR : Mem.loadInt r.dmem slot.toBitVec 8 = some oldSlot := by
    rw [loadInt_frame _ 8 hframeR (fun j hj => Or.inr ⟨j,hj,rfl⟩)]
    exact hslotWord
  have hwordR : Mem.loadInt r.dmem (r.regs.rsp+8).toBitVec 8 = some word := by
    rw [hrsp8,loadInt_frame _ 8 hframeR (fun j hj => Or.inl (hwordOwned j hj))]
    exact hword
  have htSlotR : slot = (base+27)+7+rel32Offset sa sb sc sd := by
    simpa only [Int64.add_assoc,show (27+7 : Int64)=34 by decide] using htSlot
  have hpublicationSeparate : ∀ p, publicationOwned p → ∀ j, j < 8 →
      p ≠ slot.toBitVec+BitVec.ofNat 64 j := by
    intro p hp j hj
    rcases hp with hp | ⟨i,hi,hp⟩
    · exact hslotSeparate p hp j hj
    · subst p
      exact fun he => hregistered.fresh _ (Or.inr ⟨j,hj,rfl⟩) i hi he.symm
  have hreturnPC : (base+27)+7 = base+34 := by
    simp only [Int64.add_assoc]
    rfl
  refine runsWith_post_mono ?_
    (init_publish_loaded execute publicationOwned r (base+27) slot stop
      finalizerEntry.toUInt64 foreachEntry.toUInt64 sa sb sc sd oldSlot word
      (hcode _ 27 (by decide))
      (fun e off ho hc => by
        rw [hreturnPC]
        simpa only [Int64.ofNat_add,show (.ofNat 34 : Int64)=34 by rfl,Int64.add_assoc]
          using hcode e (34+off) (by simp at ho; omega))
      hcStoreR (by simpa only [Int64.add_assoc,show (27+7 : Int64)=34 by decide] using hcReturnR)
      htSlotR (hs 27 (by decide))
      (fun off ho => by
        rw [hreturnPC]
        simpa only [Int64.ofNat_add,show (.ofNat 34 : Int64)=34 by rfl,Int64.add_assoc]
          using hs (34+off) (by simp at ho; omega))
      hslotR hwordR hreturn hclassR
      (fun j hj => Or.inr ⟨j,hj,rfl⟩)
      (fun j hj => Or.inl (by
        simpa only [Int64.add_assoc,show (27+7 : Int64)=34 by decide] using hreturnOwned j hj))
      (fun j hj => by rw [hrsp8]; exact Or.inl (hwordOwned j hj))
      hpublicationSeparate)
  intro u hu
  rcases hu with ⟨hcallerReturn,hax,hglobal,hklass⟩
  refine ⟨r.regs.rax,?_,hax,hglobal,hklass⟩
  refine ⟨hcallerReturn.value,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    exact (hcallerReturn.memory p (Or.inl (hcaller p hp))).trans (hframeR p (Or.inl (hcaller p hp)))
  · simpa only [hrsp8] using hcallerReturn.stack
  · exact (hcallerReturn.rbx.trans hregistered.frame.rbx).trans hprefixFrame.rbx
  · exact (hcallerReturn.rbp.trans hregistered.frame.rbp).trans hprefixFrame.rbp
  · exact (hcallerReturn.r12.trans hregistered.frame.r12).trans hprefixFrame.r12
  · exact (hcallerReturn.r13.trans hregistered.frame.r13).trans hprefixFrame.r13
  · exact (hcallerReturn.r14.trans hregistered.frame.r14).trans hprefixFrame.r14
  · exact (hcallerReturn.r15.trans hregistered.frame.r15).trans hprefixFrame.r15

/-- Complete fetched initializer correctness with the standard registration
runtime entry exposed explicitly. -/
theorem init_refines_runtime
    (callerOwned preserved preResources : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d : MachineData)
    (base foreachEntry finalizerEntry entry slot stop : Int64)
    (fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd : UInt8) (oldCall oldSlot word : Int)
    (hentryOutside : ∀ off : Nat, off < 39 → base+.ofNat off ≠ entry)
    (hcPrefix : BytesAt d.dmem base.toBitVec initPrefixBytes)
    (hcForeach : BytesAt d.dmem (base+8).toBitVec [0x48,0x8d,0x35,fa,fb,fc,fd])
    (hcFinalizer : BytesAt d.dmem (base+15).toBitVec [0x48,0x8d,0x3d,za,zb,zc,zd])
    (hcCall : BytesAt d.dmem (base+22).toBitVec [0xe8,ca,cb,cc,cd])
    (hcStore : BytesAt d.dmem (base+27).toBitVec [0x48,0x89,0x05,sa,sb,sc,sd])
    (hcReturn : BytesAt d.dmem (base+34).toBitVec initReturnBytes)
    (htForeach : foreachEntry = base+15+rel32Offset fa fb fc fd)
    (htFinalizer : finalizerEntry = base+22+rel32Offset za zb zc zd)
    (htCall : entry = base+27+rel32Offset ca cb cc cd)
    (htSlot : slot = base+34+rel32Offset sa sb sc sd)
    (hs : ∀ off : Nat, off < 39 → base+.ofNat off ≠ stop) (hsEntry : entry ≠ stop)
    (hcaller : ∀ p, callerOwned p → preserved p)
    (hresources : ∀ p, (preserved p ∨ ∃ j, j < 8 ∧ p = slot.toBitVec+BitVec.ofNat 64 j) → preResources p)
    (hcallSeparate : ∀ p, preResources p → ∀ j, j < 8 →
      p ≠ (d.regs.rsp-16).toBitVec+BitVec.ofNat 64 j)
    (hslotSeparate : ∀ p, preserved p → ∀ j, j < 8 → p ≠ slot.toBitVec+BitVec.ofNat 64 j)
    (hstoreOwned : ∀ j, j < 7 → preserved ((base+27).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < initReturnBytes.length → preserved ((base+34).toBitVec+BitVec.ofNat 64 j))
    (hwordOwned : ∀ j, j < 8 → preserved (d.regs.rsp.toBitVec+BitVec.ofNat 64 j))
    (hcallWord : Mem.loadInt d.dmem (d.regs.rsp-16).toBitVec 8 = some oldCall)
    (hslotWord : Mem.loadInt d.dmem slot.toBitVec 8 = some oldSlot)
    (hword : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some word)
    (hreturn : BitVec.ofInt 64 word = stop.toBitVec) (halign : d.regs.rsp.toNat % 16 = 8)
    (havailable : ∀ e : MachineData,
      (∀ p, preResources p → e.dmem.get? p = d.dmem.get? p) →
      e.regs.rsp = d.regs.rsp-16 → e.regs.rdi = finalizerEntry.toUInt64 →
      e.regs.rsi = foreachEntry.toUInt64 → available e)
    (hcontract : RegisterClassContract
      (fun p => preserved p ∨ ∃ j, j < 8 ∧ p = slot.toBitVec+BitVec.ofNat 64 j)
      available entry runtime) :
    runsWith (runtimeEngine (stepWith fetchF) entry runtime) stop
      (fun t => ∃ classPointer : UInt64,
        ByteReturn callerOwned d classPointer.toUInt8 t ∧ t.data.regs.rax = classPointer ∧
        Mem.loadInt t.data.dmem slot.toBitVec 8 = some classPointer.toNat ∧
        ExternalClassMemory t.data.dmem classPointer finalizerEntry.toUInt64 foreachEntry.toUInt64)
      9 ⟨d,base⟩ := by
  exact init_all_loaded (runtimeEngine (stepWith fetchF) entry runtime)
    callerOwned preserved preResources available runtime d base foreachEntry finalizerEntry entry slot stop
    fa fb fc fd za zb zc zd ca cb cc cd sa sb sc sd oldCall oldSlot word
    (fun e off ho => runtimeEngine_code (stepWith fetchF) entry runtime
      ⟨e,base+.ofNat off⟩ (hentryOutside off ho))
    (fun e => runtimeEngine_call (stepWith fetchF) entry runtime ⟨e,entry⟩ rfl)
    hcPrefix hcForeach hcFinalizer hcCall hcStore hcReturn htForeach htFinalizer htCall htSlot
    hs hsEntry hcaller hresources hcallSeparate hslotSeparate hstoreOwned hreturnOwned hwordOwned
    hcallWord hslotWord hword hreturn halign havailable hcontract

end Mochi.Machine.Mmap
