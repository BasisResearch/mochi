import MochiMmap.OpenPrepare

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

def openPrologueBytes (large : Bool) (ia ib ic iz oa ob oc oz : UInt8) : List UInt8 :=
  openSaveBytes large ia ib ic iz ++ openPrepareBytes large oa ob oc oz

theorem open_prologue_save_bytes (large : Bool) (ia ib ic iz oa ob oc oz : UInt8)
    {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openPrologueBytes large ia ib ic iz oa ob oc oz)) :
    BytesAt mem pc.toBitVec (openSaveBytes large ia ib ic iz) := by
  have h := bytesAt_fragment pc.toBitVec (openPrologueBytes large ia ib ic iz oa ob oc oz)
    (openSaveBytes large ia ib ic iz) 0 hc (by cases large <;> rfl)
    (by simp [openPrologueBytes,openSaveBytes,openPrepareBytes])
  simpa only [show BitVec.ofNat 64 0=0#64 by rfl,BitVec.add_zero] using h

theorem open_prologue_prepare_bytes (large : Bool) (ia ib ic iz oa ob oc oz : UInt8)
    {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec (openPrologueBytes large ia ib ic iz oa ob oc oz)) :
    BytesAt mem (pc+24).toBitVec (openPrepareBytes large oa ob oc oz) := by
  have h := bytesAt_fragment pc.toBitVec (openPrologueBytes large ia ib ic iz oa ob oc oz)
    (openPrepareBytes large oa ob oc oz) 24 hc (by cases large <;> rfl)
    (by simp [openPrologueBytes,openSaveBytes,openPrepareBytes])
  simpa only [Int64.toBitVec_add,show (24 : Int64).toBitVec=24#64 by rfl] using h

/-- Both emitted local frames place the saved canary forty-eight bytes below
the original caller stack pointer. -/
theorem open_saved_canary_address (large : Bool) (caller : MachineData) (initEntry : Int64) :
    (openSavedData large caller initEntry).regs.rsp.toBitVec+
      BitVec.ofNat 64 (openFrameSize large-16) = caller.regs.rsp.toBitVec-48#64 := by
  rw [open_saved_stack]
  cases large <;> simp only [openFrameSize,BitVec.sub_eq_add_neg,BitVec.add_assoc] <;> rfl

/-- Complete fetched constructor entry through its eleven instructions before
pthread_once. It produces the caller-return resource and a copied live canary. -/
theorem open_prologue_continuation (execute : MachineState → Effects)
    (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceEntry stop returnPC : Int64) (canary : UInt64)
    (ia ib ic iz oa ob oc oz : UInt8) (retWord oldCanary w8 w16 w24 w32 : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hSaveCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4,6,13,15,16,17] →
      BytesAt e.dmem base.toBitVec (openSaveBytes large ia ib ic iz) →
      execute ⟨e,base+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,base+.ofNat off⟩)
    (hPrepareCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9,17,20] →
      BytesAt e.dmem (base+24).toBitVec (openPrepareBytes large oa ob oc oz) →
      execute ⟨e,(base+24)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(base+24)+.ofNat off⟩)
    (hc : BytesAt caller.dmem base.toBitVec (openPrologueBytes large ia ib ic iz oa ob oc oz))
    (hProtectedSave : ∀ p, callerOwned p → saveOwned p)
    (hProtectedPrepare : ∀ p, callerOwned p → prepareOwned p)
    (hCodeOwned : ∀ i, i < 51 → callerOwned (base.toBitVec+BitVec.ofNat 64 i))
    (hTlsOwned : ∀ i, i < 8 → callerOwned (fsBase+40#64+BitVec.ofNat 64 i))
    (hCanaryOwned : ∀ i, i < 8 → saveOwned (caller.regs.rsp.toBitVec-48#64+BitVec.ofNat 64 i))
    (hReturnOwned : ∀ off : Nat, off ∈ [0,8,16,24,32] → ∀ i, i < 8 →
      prepareOwned (caller.regs.rsp.toBitVec-32#64+BitVec.ofNat 64 off+BitVec.ofNat 64 i))
    (hSaveDisjoint : ∀ off : Nat, off ∈ [8,16,24,32] → ∀ p, saveOwned p → ∀ j, j < 8 →
      p ≠ caller.regs.rsp.toBitVec-BitVec.ofNat 64 off+BitVec.ofNat 64 j)
    (hPrepareDisjoint : ∀ p, prepareOwned p → ∀ j, j < 8 →
      p ≠ caller.regs.rsp.toBitVec-48#64+BitVec.ofNat 64 j)
    (htls : Mem.loadInt caller.dmem (fsBase+40#64) 8 = some canary.toNat)
    (hslot : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-48#64) 8 = some oldCanary)
    (hret : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8 = some retWord)
    (hretValue : BitVec.ofInt 64 retWord = returnPC.toBitVec)
    (hInitTarget : initEntry = base+13+rel32Offset ia ib ic iz)
    (hOnceTarget : onceEntry = base+51+rel32Offset oa ob oc oz)
    (hs : ∀ off : Nat, off < 51 → base+.ofNat off ≠ stop)
    (h8 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-32#64) 8 = some w32)
    (cont : ∀ e : MachineData,
      e.regs = (openPreparedData large (openSavedData large caller initEntry) canary onceEntry).regs →
      e.dmem = (openPreparedData large (openSavedData large caller initEntry) canary onceEntry).dmem →
      e.zmms = caller.zmms → OpenReturnStack large e caller returnPC →
      Mem.loadInt e.dmem (fsBase+40#64) 8 = some canary.toNat →
      Mem.loadInt e.dmem (e.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8 = some canary.toNat →
      (∀ p, callerOwned p → e.dmem.get? p = caller.dmem.get? p) →
      runsWith execute stop post fuel ⟨e,base+51⟩) :
    runsWith execute stop post (fuel+11) ⟨caller,base⟩ := by
  have codeOwned (offset i : Nat) (hi : offset+i < 51) :
      callerOwned ((base+.ofNat offset).toBitVec+BitVec.ofNat 64 i) := by
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',BitVec.ofNat_add,BitVec.add_assoc] using
      hCodeOwned (offset+i) hi
  have hsSave (off : Nat) (ho : off ∈ [0,4,6,13,15,16,17]) : base+.ofNat off ≠ stop := by
    have hfit : ∀ i ∈ ([0,4,6,13,15,16,17] : List Nat), i < 51 := by decide
    exact hs off (hfit off ho)
  have hsPrepare (off : Nat) (ho : off ∈ [0,9,17,20]) : (base+24)+.ofNat off ≠ stop := by
    have hfit : ∀ i ∈ ([0,9,17,20] : List Nat), 24+i < 51 := by decide
    simpa only [Int64.ofNat_add,Int64.add_assoc,show (Int64.ofNat 24 : Int64)=24 by rfl] using hs (24+off) (hfit off ho)
  have hcSave := open_prologue_save_bytes large ia ib ic iz oa ob oc oz base hc
  have hcPrepare := open_prologue_prepare_bytes large ia ib ic iz oa ob oc oz base hc
  have hSaveOwned (i : Nat) (hi : i < 24) : saveOwned (base.toBitVec+BitVec.ofNat 64 i) :=
    hProtectedSave _ (hCodeOwned i (by omega))
  have hPrepareSaveOwned (i : Nat) (hi : i < (openPrepareBytes large oa ob oc oz).length) :
      saveOwned ((base+24).toBitVec+BitVec.ofNat 64 i) := by
    have hbound : i < 27 := by simpa [openPrepareBytes] using hi
    exact hProtectedSave _ (codeOwned 24 i (by omega))
  have hPrepareOwned (i : Nat) (hi : i < 27) :
      prepareOwned ((base+24).toBitVec+BitVec.ofNat 64 i) :=
    hProtectedPrepare _ (codeOwned 24 i (by omega))
  change runsWith execute stop post ((fuel+4)+7) ⟨caller,base⟩
  refine open_save_loaded execute saveOwned large fsBase caller base initEntry stop
    ia ib ic iz (fuel+4) post hSaveCode hcSave hSaveOwned hSaveDisjoint hInitTarget hsSave
    w8 w16 w24 w32 h8 h16 h24 h32 ?_
  intro saved hregs hmem hvec hSaveFrame
  have hcPrepareSaved : BytesAt saved.dmem (base+24).toBitVec (openPrepareBytes large oa ob oc oz) :=
    bytesAt_frame hSaveFrame hPrepareSaveOwned hcPrepare
  have hcanaryAddress : saved.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16) =
      caller.regs.rsp.toBitVec-48#64 := by
    rw [hregs]
    exact open_saved_canary_address large caller initEntry
  have htlssaved : Mem.loadInt saved.dmem (fsBase+40#64) 8 = some canary.toNat :=
    (loadInt_frame _ _ hSaveFrame (fun i hi => hProtectedSave _ (hTlsOwned i hi))).trans htls
  have hslotsaved : Mem.loadInt saved.dmem
      (saved.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8 = some oldCanary := by
    rw [hcanaryAddress]
    exact (loadInt_frame _ _ hSaveFrame hCanaryOwned).trans hslot
  have hdisPrepare : ∀ p, prepareOwned p → ∀ j, j < 8 → p ≠
      saved.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)+BitVec.ofNat 64 j := by
    intro p hp j hj
    rw [hcanaryAddress]
    exact hPrepareDisjoint p hp j hj
  have hstackSaved := OpenReturnStack.frame (fun _ => True) large
    (openSavedData large caller initEntry) saved caller returnPC
    (OpenReturnStack.saved large caller initEntry returnPC retWord hret hretValue)
    (congrArg (fun rs => rs.rsp) hregs) (congrArg (fun rs => rs.r14) hregs)
    (congrArg (fun rs => rs.r15) hregs)
    (fun p _ => congrArg (fun mem => mem.get? p) hmem) (by intros; trivial)
  have hReturnBase : saved.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large) =
      caller.regs.rsp.toBitVec-32#64 := by
    rw [hregs,open_saved_stack,BitVec.sub_add_cancel]
  have hReturnPrepared (off : Nat) (ho : off ∈ [0,8,16,24,32]) (i : Nat) (hi : i < 8) :
      prepareOwned (saved.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large)+
        BitVec.ofNat 64 off+BitVec.ofNat 64 i) := by
    rw [hReturnBase]
    exact hReturnOwned off ho i hi
  refine open_prepare_loaded execute prepareOwned large fsBase saved (base+24) onceEntry stop
    canary oldCanary oa ob oc oz fuel post hPrepareCode hcPrepareSaved hPrepareOwned hdisPrepare
    htlssaved hslotsaved ?_ hsPrepare ?_
  · simpa only [Int64.add_assoc base 24 27,show (24+27 : Int64)=51 by decide] using hOnceTarget
  · intro hPrepareFrame hCanaryWord
    let finished := openPreparedData large saved canary onceEntry
    have hstackFinished := OpenReturnStack.frame prepareOwned large saved finished caller returnPC hstackSaved
      rfl rfl rfl hPrepareFrame hReturnPrepared
    have htlsFinished : Mem.loadInt finished.dmem (fsBase+40#64) 8 = some canary.toNat :=
      (loadInt_frame _ _ hPrepareFrame (fun i hi => hProtectedPrepare _ (hTlsOwned i hi))).trans htlssaved
    have hfinish := cont finished
      (by simp only [finished,openPreparedData,hregs])
      (by simp only [finished,openPreparedData,hregs,hmem]) hvec hstackFinished htlsFinished hCanaryWord
      (fun p hp => (hPrepareFrame p (hProtectedPrepare p hp)).trans (hSaveFrame p (hProtectedSave p hp)))
    simpa only [Int64.add_assoc base 24 27,show (24+27 : Int64)=51 by decide] using hfinish

theorem open_prologue_loaded (execute : MachineState → Effects)
    (callerOwned saveOwned prepareOwned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (caller : MachineData)
    (base initEntry onceEntry stop : Int64) (canary : UInt64)
    (ia ib ic iz oa ob oc oz : UInt8) (retWord oldCanary w8 w16 w24 w32 : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (hSaveCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,4,6,13,15,16,17] →
      BytesAt e.dmem base.toBitVec (openSaveBytes large ia ib ic iz) →
      execute ⟨e,base+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,base+.ofNat off⟩)
    (hPrepareCode : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,9,17,20] →
      BytesAt e.dmem (base+24).toBitVec (openPrepareBytes large oa ob oc oz) →
      execute ⟨e,(base+24)+.ofNat off⟩ = stepWith (fetchG fsBase) ⟨e,(base+24)+.ofNat off⟩)
    (hc : BytesAt caller.dmem base.toBitVec (openPrologueBytes large ia ib ic iz oa ob oc oz))
    (hProtectedSave : ∀ p, callerOwned p → saveOwned p)
    (hProtectedPrepare : ∀ p, callerOwned p → prepareOwned p)
    (hCodeOwned : ∀ i, i < 51 → callerOwned (base.toBitVec+BitVec.ofNat 64 i))
    (hTlsOwned : ∀ i, i < 8 → callerOwned (fsBase+40#64+BitVec.ofNat 64 i))
    (hCanaryOwned : ∀ i, i < 8 → saveOwned (caller.regs.rsp.toBitVec-48#64+BitVec.ofNat 64 i))
    (hReturnOwned : ∀ off : Nat, off ∈ [0,8,16,24,32] → ∀ i, i < 8 →
      prepareOwned (caller.regs.rsp.toBitVec-32#64+BitVec.ofNat 64 off+BitVec.ofNat 64 i))
    (hSaveDisjoint : ∀ off : Nat, off ∈ [8,16,24,32] → ∀ p, saveOwned p → ∀ j, j < 8 →
      p ≠ caller.regs.rsp.toBitVec-BitVec.ofNat 64 off+BitVec.ofNat 64 j)
    (hPrepareDisjoint : ∀ p, prepareOwned p → ∀ j, j < 8 →
      p ≠ caller.regs.rsp.toBitVec-48#64+BitVec.ofNat 64 j)
    (htls : Mem.loadInt caller.dmem (fsBase+40#64) 8 = some canary.toNat)
    (hslot : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-48#64) 8 = some oldCanary)
    (hret : Mem.loadInt caller.dmem caller.regs.rsp.toBitVec 8 = some retWord)
    (hretValue : BitVec.ofInt 64 retWord = stop.toBitVec)
    (hInitTarget : initEntry = base+13+rel32Offset ia ib ic iz)
    (hOnceTarget : onceEntry = base+51+rel32Offset oa ob oc oz)
    (hs : ∀ off : Nat, off < 51 → base+.ofNat off ≠ stop)
    (h8 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt caller.dmem (caller.regs.rsp.toBitVec-32#64) 8 = some w32)
    (cont : ∀ e : MachineData,
      e.regs = (openPreparedData large (openSavedData large caller initEntry) canary onceEntry).regs →
      e.dmem = (openPreparedData large (openSavedData large caller initEntry) canary onceEntry).dmem →
      e.zmms = caller.zmms → OpenReturnStack large e caller stop →
      Mem.loadInt e.dmem (fsBase+40#64) 8 = some canary.toNat →
      Mem.loadInt e.dmem (e.regs.rsp.toBitVec+BitVec.ofNat 64 (openFrameSize large-16)) 8 = some canary.toNat →
      (∀ p, callerOwned p → e.dmem.get? p = caller.dmem.get? p) →
      runsWith execute stop post fuel ⟨e,base+51⟩) :
    runsWith execute stop post (fuel+11) ⟨caller,base⟩ := by
  exact open_prologue_continuation execute callerOwned saveOwned prepareOwned large fsBase caller
    base initEntry onceEntry stop stop canary ia ib ic iz oa ob oc oz retWord oldCanary w8 w16 w24 w32
    fuel post hSaveCode hPrepareCode hc hProtectedSave hProtectedPrepare hCodeOwned hTlsOwned hCanaryOwned
    hReturnOwned hSaveDisjoint hPrepareDisjoint htls hslot hret hretValue hInitTarget hOnceTarget hs
    h8 h16 h24 h32 cont

end Mochi.Machine.Mmap
