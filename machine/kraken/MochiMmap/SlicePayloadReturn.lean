import MochiMmap.SlicePayloadPrepare
import MochiMmap.SliceMemcpyReturn
import MochiMmap.CallSpill

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The complete payload block prepares the remaining memcpy arguments,
copies the suffix and returns the exact array with its caller frame. -/
theorem slice_payload_complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d caller : MachineData) (base entry stop : Int64) (pointer payload : UInt64)
    (B : ByteArray) (k : Nat) (a b c z : UInt8) (oldCall oldSpill : Int)
    (hprepareCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [176,179,181,184,189,193,198] →
      BytesAt e.dmem (base+176).toBitVec slicePayloadPrefixBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hcallCode : ∀ e : MachineData, BytesAt e.dmem (base+201).toBitVec [0xe8,a,b,c,z] →
      execute ⟨e,base+201⟩ = stepWith fetchF ⟨e,base+201⟩)
    (hruntime : ∀ e : MachineData, execute ⟨e,entry⟩ = runtime ⟨e,entry⟩)
    (hreloadCode : ∀ e : MachineData, BytesAt e.dmem (base+206).toBitVec slicePayloadReloadBytes →
      execute ⟨e,base+206⟩ = stepWith fetchF ⟨e,base+206⟩)
    (hreturnCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [211,215,216,217,220,222,224] →
      BytesAt e.dmem (base+211).toBitVec slicePayloadReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hcPrepare : BytesAt d.dmem (base+176).toBitVec slicePayloadPrefixBytes)
    (hcCall : BytesAt d.dmem (base+201).toBitVec [0xe8,a,b,c,z])
    (hcReload : BytesAt d.dmem (base+206).toBitVec slicePayloadReloadBytes)
    (hcReturn : BytesAt d.dmem (base+211).toBitVec slicePayloadReturnBytes)
    (ht : entry = base+206+rel32Offset a b c z)
    (hs : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ stop) (hsEntry : entry ≠ stop)
    (hprepareOwned : ∀ j, j < slicePayloadPrefixBytes.length → owned ((base+176).toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((base+201).toBitVec+BitVec.ofNat 64 j))
    (hreloadOwned : ∀ j, j < slicePayloadReloadBytes.length → owned ((base+206).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < slicePayloadReturnBytes.length → owned ((base+211).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < 24 → owned (pointer.toBitVec+BitVec.ofNat 64 j))
    (hprefixOwned : ∀ j, j < k → owned (pointer.toBitVec+BitVec.ofNat 64 j+24#64))
    (hsourceOwned : ∀ j, j < B.size-k → owned ((payload+d.regs.rsi).toBitVec+BitVec.ofNat 64 j))
    (hcallDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hspillDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
    (hprotected : ∀ p, owned p → ∀ j, j < B.size-k →
      p ≠ pointer.toBitVec+BitVec.ofNat 64 k+24#64+BitVec.ofNat 64 j)
    (htailCall : ∀ j, j < B.size-k → ∀ i, i < 8 →
      pointer.toBitVec+BitVec.ofNat 64 k+24#64+BitVec.ofNat 64 j ≠
        d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (htailSpill : ∀ j, j < B.size-k → ∀ i, i < 8 →
      pointer.toBitVec+BitVec.ofNat 64 k+24#64+BitVec.ofNat 64 j ≠
        d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hspill : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 = some oldSpill)
    (halign : (d.regs.rsp-8).toNat % 16 = 8)
    (havailable : ∀ e : MachineData,
      e.dmem = Mem.storeInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 d.regs.rcx.toBitVec.toInt →
      e.regs = { d.regs with
        rdx := d.regs.rbp-d.regs.rbx
        rsi := payload+d.regs.rsi
        rdi := d.regs.rcx+d.regs.rbx+24 } →
      available (nearCallData e (base+206)))
    (hk : k < B.size) (hlen : d.regs.rbp.toNat = B.size) (hcounter : d.regs.rbx.toNat = k)
    (hpointer : d.regs.rcx = pointer)
    (hpayload : Mem.loadInt d.dmem d.regs.r13.toBitVec 8 = some payload.toNat)
    (hmeta : ByteArrayMeta d.dmem pointer B)
    (hcount : Mem.loadInt d.dmem pointer.toBitVec 4 = some 1)
    (hwidth : Mem.loadInt d.dmem (pointer.toBitVec+6#64) 1 = some 1)
    (hcapacity : Mem.loadInt d.dmem (pointer.toBitVec+16#64) 8 = some B.size)
    (halignedPointer : pointer.toNat % 8 = 0) (hnonnull : pointer ≠ 0)
    (hprefix : ∀ j, j < k → Mem.loadInt d.dmem
      (pointer.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some (B[j]?.getD 0).toNat)
    (hread : ∀ j, j < B.size-k → Mem.loadInt d.dmem
      ((payload+d.regs.rsi).toBitVec+BitVec.ofNat 64 j) 1 = some (B[k+j]?.getD 0).toNat)
    (hwrite : ∀ j, j < B.size-k → ∃ old : Int, Mem.loadInt d.dmem
      (pointer.toBitVec+BitVec.ofNat 64 k+24#64+BitVec.ofNat 64 j) 1 = some old)
    (hcontract : MemcpyContract (fun p => owned p ∨ ∃ j, j < 8 ∧
      p = d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j) available entry runtime)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size ∧
        t.data.regs.rax = pointer ∧ t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+4#64) 2 =
          Mem.loadInt d.dmem (pointer.toBitVec+4#64) 2)
      17 ⟨d,base+176⟩ := by
  let resources : BitVec 64 → Prop := fun p => owned p ∨ ∃ j, j < 8 ∧
    p = d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j
  refine slice_payload_prepare execute owned d base stop payload oldSpill 10 _
    hprepareCode hcPrepare hprepareOwned hspillDisjoint
    (fun pc hp => hs pc (by simp at hp; omega)) (by omega) hpayload hspill ?_
  intro e hmem _ hregs hframe
  have hsp : e.regs.rsp = d.regs.rsp := by rw [hregs]
  have h14 : e.regs.r14 = d.regs.r14 := by rw [hregs]
  have h15 : e.regs.r15 = d.regs.r15 := by rw [hregs]
  have hlenE : e.regs.rdx.toNat = B.size-k := by
    rw [hregs,UInt64.toNat_sub_of_le _ _ (show d.regs.rbx.toNat ≤ d.regs.rbp.toNat by omega),hlen,hcounter]
  have hcounterWord : d.regs.rbx.toBitVec = BitVec.ofNat 64 k := by rw [←hcounter]; simp
  have hdest : e.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 k+24#64 := by
    simp only [hregs,UInt64.toBitVec_add,hpointer,hcounterWord]
    rfl
  have hsrc : e.regs.rsi = payload+d.regs.rsi := by rw [hregs]
  have hcallDisjointE : ∀ p, resources p → ∀ j, j < 8 →
      p ≠ e.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j := by
    intro p hp j hj
    rw [hsp]
    rcases hp with hp | ⟨i,hi,rfl⟩
    · exact hcallDisjoint p hp j hj
    · exact (call_spill_disjoint d.regs.rsp.toBitVec j i hj hi).symm
  have hcallFrame := nearCallData_memory resources e (base+206) hcallDisjointE
  have hload (address : BitVec 64) (width : Nat)
      (ho : ∀ j, j < width → owned (address+BitVec.ofNat 64 j)) :
      Mem.loadInt e.dmem address width = Mem.loadInt d.dmem address width :=
    loadInt_frame address width hframe ho
  have hheaderLoad (offset width : Nat) (hfit : offset+width ≤ 24) :
      Mem.loadInt e.dmem (pointer.toBitVec+BitVec.ofNat 64 offset) width =
        Mem.loadInt d.dmem (pointer.toBitVec+BitVec.ofNat 64 offset) width := by
    apply hload
    intro j hj
    have h := hheaderOwned (offset+j) (by omega)
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using h
  have hmetaE := hmeta.frame hframe
    (fun j hj => by
      have h := hheaderOwned (7+j) (by omega)
      simpa only [BitVec.ofNat_add,BitVec.add_assoc] using h)
    (fun j hj => by
      have h := hheaderOwned (8+j) (by omega)
      simpa only [BitVec.ofNat_add,BitVec.add_assoc] using h)
  have hcountE : Mem.loadInt e.dmem pointer.toBitVec 4 = some 1 := by
    have h := hheaderLoad 0 4 (by decide)
    simp only [BitVec.add_zero] at h
    exact h.trans hcount
  have hwidthE := (hheaderLoad 6 1 (by decide)).trans hwidth
  have hcapacityE := (hheaderLoad 16 8 (by decide)).trans hcapacity
  have hclassE := hheaderLoad 4 2 (by decide)
  have hstackE := hstack.frame owned d e caller stop hsp h14 h15 hframe hstackOwned
  have hcCallE := bytesAt_frame hframe (by simpa using hcallOwned) hcCall
  have hcReturnE := bytesAt_frame hframe hreturnOwned hcReturn
  have hcReloadE := bytesAt_frame hframe hreloadOwned hcReload
  have hcReloadCall := bytesAt_frame hcallFrame (fun j hj => Or.inl (hreloadOwned j hj)) hcReloadE
  have hcallSlotE : Mem.loadInt e.dmem (e.regs.rsp.toBitVec-8#64) 8 = some oldCall := by
    rw [hsp,hmem]
    apply Eq.trans _ hslot
    apply Mem.loadInt_congr
    intro i hi
    exact Mem.get?_storeInt_of_ne _ _ _ _ _ (fun j hj =>
      call_spill_disjoint d.regs.rsp.toBitVec i j hi hj)
  obtain ⟨spillWord,hspillE,hspillWord⟩ := stored_word d.dmem
    (d.regs.rsp.toBitVec+8#64) d.regs.rcx.toBitVec
  rw [←hmem] at hspillE
  have hspillCall : Mem.loadInt (nearCallData e (base+206)).dmem
      (e.regs.rsp.toBitVec+8#64) 8 = some spillWord := by
    rw [hsp]
    exact (loadInt_frame _ 8 hcallFrame (fun j hj => Or.inr ⟨j,hj,rfl⟩)).trans hspillE
  have hprefixE (j : Nat) (hj : j < k) : Mem.loadInt e.dmem
      (pointer.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some (B[j]?.getD 0).toNat := by
    apply Eq.trans _ (hprefix j hj)
    apply hload
    intro i hi
    have hz : i = 0 := by omega
    subst i
    simpa only [BitVec.add_zero] using hprefixOwned j hj
  have hreadCall (j : Nat) (hj : j < e.regs.rdx.toNat) :
      Mem.loadInt (nearCallData e (base+206)).dmem
        (e.regs.rsi.toBitVec+BitVec.ofNat 64 j) 1 = some (B[k+j]?.getD 0).toNat := by
    have hj' : j < B.size-k := by omega
    rw [hsrc]
    have ho : ∀ i, i < 1 → owned ((payload+d.regs.rsi).toBitVec+BitVec.ofNat 64 j+BitVec.ofNat 64 i) := by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simpa only [BitVec.add_zero] using hsourceOwned j hj'
    exact (loadInt_frame _ 1 hcallFrame (fun i hi => Or.inl (ho i hi))).trans
      ((hload _ 1 ho).trans (hread j hj'))
  have hwriteCall (j : Nat) (hj : j < e.regs.rdx.toNat) : ∃ old : Int,
      Mem.loadInt (nearCallData e (base+206)).dmem
        (e.regs.rdi.toBitVec+BitVec.ofNat 64 j) 1 = some old := by
    have hj' : j < B.size-k := by omega
    obtain ⟨old,hOld⟩ := hwrite j hj'
    refine ⟨old,?_⟩
    rw [hdest]
    apply Eq.trans _ hOld
    have hcallTail := nearCallData_memory
      (fun p => p = pointer.toBitVec+BitVec.ofNat 64 k+24#64+BitVec.ofNat 64 j)
      e (base+206) (by
        intro p hp i hi
        rw [hp,hsp]
        exact htailCall j hj' i hi)
    have hcallLoad := loadInt_frame
      (pointer.toBitVec+BitVec.ofNat 64 k+24#64+BitVec.ofNat 64 j) 1 hcallTail (by
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simp only [BitVec.add_zero])
    apply hcallLoad.trans
    rw [hmem]
    apply Mem.loadInt_congr
    intro i hi
    have hz : i = 0 := by omega
    subst i
    simp only [BitVec.add_zero]
    exact Mem.get?_storeInt_of_ne _ _ _ _ _ (htailSpill j hj')
  apply runsWith_post_mono (h := slice_memcpy_returns execute resources available runtime e caller
    base entry stop pointer B k a b c z oldCall spillWord
    (hcallCode e hcCallE) (hruntime _) hreloadCode hreturnCode hcCallE ht hcReloadCall hcReturnE
    (hs 201 (by decide)) hsEntry (hs 206 (by decide))
    (fun pc hp => hs pc (by simp at hp; omega)) hcallSlotE hcallDisjointE
    (havailable e hmem hregs) (by simpa only [nearCallData,eqCallData,hsp] using halign)
    (fun j hj => Or.inl (hreloadOwned j hj)) (fun j hj => Or.inl (hreturnOwned j hj))
    (fun offset ho j hj => by rw [hsp]; exact Or.inl (hstackOwned offset ho j hj))
    hspillCall (by simpa only [hpointer] using hspillWord)
    (fun j hj => by rw [hsp]; exact Or.inr ⟨j,hj,rfl⟩)
    (fun j hj => Or.inl (hheaderOwned j hj)) (fun j hj => Or.inl (hprefixOwned j hj))
    (by omega) hlenE hdest hmetaE hcountE hwidthE hcapacityE halignedPointer hnonnull
    hprefixE hreadCall hwriteCall
    (by
      intro i hi j hj
      rw [hsrc,hdest]
      exact hprotected _ (hsourceOwned i (by omega)) j (by omega))
    (by
      intro p hp j hj
      rw [hdest]
      rcases hp with hp | ⟨i,hi,rfl⟩
      · exact hprotected p hp j (by omega)
      · exact (htailSpill j (by omega) i hi).symm)
    hcontract hstackE)
  intro t htResult
  refine ⟨ArrayReturn.rebase (caller := { caller with dmem := d.dmem }) (before := e.dmem)
    htResult.1 (fun _ hp => Or.inl hp) hframe,htResult.2.1,htResult.2.2.1,htResult.2.2.2.1,
    htResult.2.2.2.2.1,htResult.2.2.2.2.2.1,htResult.2.2.2.2.2.2.1,?_⟩
  exact htResult.2.2.2.2.2.2.2.trans hclassE

end Mochi.Machine.Mmap
