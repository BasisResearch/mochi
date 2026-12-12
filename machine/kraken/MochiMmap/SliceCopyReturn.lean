import MochiMmap.SliceCopyPrefix
import MochiMmap.SlicePayloadReturn
import MochiMmap.CopyOwnership

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The complete nonempty copy body handles the saved-header prefix and mapped
payload, then returns the exact initialized array and original caller frame. -/
theorem slice_copy_complete (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d caller : MachineData) (base entry stop : Int64) (pointer payload : UInt64)
    (B : ByteArray) (start : Nat) (a b c z : UInt8) (oldCall oldSpill : Int)
    (hloopCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [128,132,136,138,143,147,151,154] →
      BytesAt e.dmem (base+128).toBitVec sliceCopyLoopBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hshortCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [156,160,163,164,165,167,169] →
      BytesAt e.dmem (base+156).toBitVec sliceShortReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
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
    (hcLoop : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (hcShort : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hcPrepare : BytesAt d.dmem (base+176).toBitVec slicePayloadPrefixBytes)
    (hcCall : BytesAt d.dmem (base+201).toBitVec [0xe8,a,b,c,z])
    (hcReload : BytesAt d.dmem (base+206).toBitVec slicePayloadReloadBytes)
    (hcReturn : BytesAt d.dmem (base+211).toBitVec slicePayloadReturnBytes)
    (ht : entry = base+206+rel32Offset a b c z)
    (hs : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ stop) (hsEntry : entry ≠ stop)
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hshortOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hprepareOwned : ∀ j, j < slicePayloadPrefixBytes.length → owned ((base+176).toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((base+201).toBitVec+BitVec.ofNat 64 j))
    (hreloadOwned : ∀ j, j < slicePayloadReloadBytes.length → owned ((base+206).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < slicePayloadReturnBytes.length → owned ((base+211).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < 24 → owned (pointer.toBitVec+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < min B.size (16-start) →
      owned (d.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64))
    (hmapOwned : ∀ j, j < 8 → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 j))
    (hpayloadOwned : ∀ j, j < B.size-min B.size (16-start) →
      owned (payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start))+BitVec.ofNat 64 j))
    (hfresh : ∀ p, owned p → ∀ j, j < B.size →
      p ≠ pointer.toBitVec+BitVec.ofNat 64 j+24#64)
    (hcallDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hspillDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
    (hheapCall : ∀ j, j < B.size → ∀ i, i < 8 →
      pointer.toBitVec+BitVec.ofNat 64 j+24#64 ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hheapSpill : ∀ j, j < B.size → ∀ i, i < 8 →
      pointer.toBitVec+BitVec.ofNat 64 j+24#64 ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hspill : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 = some oldSpill)
    (halign : (d.regs.rsp-8).toNat % 16 = 8)
    (havailable : ∀ e : MachineData, e.regs.rsp = d.regs.rsp-8 →
      e.regs.rsi.toBitVec = payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start)) →
      e.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 (min B.size (16-start))+24#64 →
      e.regs.rdx.toNat = B.size-min B.size (16-start) → available e)
    (hbound : start+B.size < 2^63) (hnonempty : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hlen : d.regs.rbp.toNat = B.size)
    (hcounter : d.regs.rbx.toNat = 0) (hpointer : d.regs.rcx = pointer)
    (hpayload : Mem.loadInt d.dmem d.regs.r13.toBitVec 8 = some payload.toNat)
    (hmeta : ByteArrayMeta d.dmem pointer B)
    (hcount : Mem.loadInt d.dmem pointer.toBitVec 4 = some 1)
    (hwidth : Mem.loadInt d.dmem (pointer.toBitVec+6#64) 1 = some 1)
    (hcapacity : Mem.loadInt d.dmem (pointer.toBitVec+16#64) 8 = some B.size)
    (halignedPointer : pointer.toNat % 8 = 0) (hnonnull : pointer ≠ 0)
    (hread : ∀ j, j < min B.size (16-start) → Mem.loadInt d.dmem
      (d.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hreadPayload : ∀ j, j < B.size-min B.size (16-start) → Mem.loadInt d.dmem
      (payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start))+BitVec.ofNat 64 j) 1 =
        some (B[min B.size (16-start)+j]?.getD 0).toNat)
    (hwrite : ∀ j, j < B.size → ∃ old : Int, Mem.loadInt d.dmem
      (pointer.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some old)
    (hcontract : MemcpyContract
      (fun p => (owned p ∨ ∃ j, j < min B.size (16-start) ∧
        p = pointer.toBitVec+BitVec.ofNat 64 j+24#64) ∨
        ∃ j, j < 8 ∧ p = d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
      available entry runtime)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size ∧
        t.data.regs.rax = pointer ∧ t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+4#64) 2 =
          Mem.loadInt d.dmem (pointer.toBitVec+4#64) 2)
      (20+8*min B.size (16-start)) ⟨d,base+128⟩ := by
  let k := min B.size (16-start)
  let resources : BitVec 64 → Prop := fun p => owned p ∨
    (∃ j, j < 8 ∧ p = d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j) ∨
    (∃ j, j < 8 ∧ p = d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j) ∨
    ∃ j, k ≤ j ∧ j < B.size ∧ p = pointer.toBitVec+BitVec.ofNat 64 j+24#64
  let runtimeOwned : BitVec 64 → Prop := fun p => owned p ∨ ∃ j, j < k ∧
    p = pointer.toBitVec+BitVec.ofNat 64 j+24#64
  have hheaderLoad {mem : DataMem} (hf : ∀ p, owned p → mem.get? p = d.dmem.get? p)
      (offset width : Nat) (hfit : offset+width ≤ 24) :
      Mem.loadInt mem (pointer.toBitVec+BitVec.ofNat 64 offset) width =
        Mem.loadInt d.dmem (pointer.toBitVec+BitVec.ofNat 64 offset) width := by
    apply loadInt_frame _ _ hf
    intro j hj
    have h := hheaderOwned (offset+j) (by omega)
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using h
  have htagOwned : ∀ j, j < 1 → owned (pointer.toBitVec+7#64+BitVec.ofNat 64 j) := by
    intro j hj
    have h := hheaderOwned (7+j) (by omega)
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using h
  have hsizeOwned : ∀ j, j < 8 → owned (pointer.toBitVec+8#64+BitVec.ofNat 64 j) := by
    intro j hj
    have h := hheaderOwned (8+j) (by omega)
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using h
  have htail (j : Nat) : pointer.toBitVec+BitVec.ofNat 64 k+24#64+BitVec.ofNat 64 j =
      pointer.toBitVec+BitVec.ofNat 64 (k+j)+24#64 := by
    simp only [BitVec.ofNat_add]
    ac_rfl
  apply runsWith_fuel_mono (n := 17+8*k+3) (by omega)
  refine slice_copy_prefix_framed execute resources k d base stop start B.size 0 (fun j => B[j]?.getD 0)
    17 _ hloopCode hcLoop (fun j hj => Or.inl (hloopOwned j hj))
    (fun j hj => Or.inl (hsourceOwned j hj)) ?_
    (fun pc hp => hs pc (by simp at hp; omega)) hbound hstart hlen hcounter hnonempty
    (by simp only [Nat.zero_add,k]) hread (by simpa only [hpointer] using hwrite) (by omega) ?_ ?_
  · intro p hp j hj
    rw [hpointer]
    rcases hp with hp | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hik,hi,rfl⟩
    · exact hfresh p hp j (by omega)
    · exact (hheapCall j (by omega) i hi).symm
    · exact (hheapSpill j (by omega) i hi).symm
    · exact payload_address_ne pointer.toBitVec i j (by omega) (by omega) (by omega)
  · intro g hcopy _ hcopied
    have hf : ∀ p, owned p → g.dmem.get? p = d.dmem.get? p := fun p hp => hcopy.memory p (Or.inl hp)
    have hrcx : g.regs.rcx = pointer :=
      (UInt64.toBitVec_inj.mp (hcopy.reg .rcx (by simp))).trans hpointer
    have hsp : g.regs.rsp = d.regs.rsp := UInt64.toBitVec_inj.mp (hcopy.reg .rsp (by simp))
    have h14 : g.regs.r14 = d.regs.r14 := UInt64.toBitVec_inj.mp (hcopy.reg .r14 (by simp))
    have h15 : g.regs.r15 = d.regs.r15 := UInt64.toBitVec_inj.mp (hcopy.reg .r15 (by simp))
    have hstackG := hstack.frame owned d g caller stop hsp h14 h15 hf hstackOwned
    have harray : ByteArrayMemory g.dmem pointer B := by
      refine ⟨hmeta.frame hf htagOwned hsizeOwned,?_⟩
      intro i hi
      simpa only [hrcx,BitVec.ofNat_toNat,BitVec.setWidth_eq] using hcopied i.toNat hi
    apply runsWith_fuel_mono (n := 7) (by decide)
    apply runsWith_post_mono (h := slice_short_returns execute g caller base stop hshortCode
      (bytesAt_frame hf hshortOwned hcShort) (fun pc hp => hs pc (by simp at hp; omega)) hstackG)
    intro t htResult
    refine ⟨ArrayReturn.of_result owned { caller with dmem := d.dmem } g.dmem g.zmms g.regs.rcx B t
      (by simpa only [hrcx] using harray) hf htResult,?_,?_,?_,htResult.1.trans hrcx,?_,?_,?_⟩
    · have hh := hheaderLoad hf 0 4 (by decide)
      simp only [BitVec.add_zero] at hh
      simpa only [htResult.2.1,htResult.1,hrcx] using hh.trans hcount
    · simpa only [htResult.2.1,htResult.1,hrcx] using (hheaderLoad hf 6 1 (by decide)).trans hwidth
    · simpa only [htResult.2.1,htResult.1,hrcx] using (hheaderLoad hf 16 8 (by decide)).trans hcapacity
    · simpa only [htResult.1,hrcx] using halignedPointer
    · simpa only [htResult.1,hrcx] using hnonnull
    · simpa only [htResult.2.1,htResult.1,hrcx] using hheaderLoad hf 4 2 (by decide)
  · intro g hcopy hcounterG hoffset hcopied hremaining
    have hf : ∀ p, owned p → g.dmem.get? p = d.dmem.get? p := fun p hp => hcopy.memory p (Or.inl hp)
    have hrcx : g.regs.rcx = pointer :=
      (UInt64.toBitVec_inj.mp (hcopy.reg .rcx (by simp))).trans hpointer
    have hsp : g.regs.rsp = d.regs.rsp := UInt64.toBitVec_inj.mp (hcopy.reg .rsp (by simp))
    have h14 : g.regs.r14 = d.regs.r14 := UInt64.toBitVec_inj.mp (hcopy.reg .r14 (by simp))
    have h15 : g.regs.r15 = d.regs.r15 := UInt64.toBitVec_inj.mp (hcopy.reg .r15 (by simp))
    have h13 : g.regs.r13 = d.regs.r13 := UInt64.toBitVec_inj.mp (hcopy.reg .r13 (by simp))
    have hbp : g.regs.rbp = d.regs.rbp := UInt64.toBitVec_inj.mp (hcopy.reg .rbp (by simp))
    have hlenG : g.regs.rbp.toNat = B.size := (congrArg UInt64.toNat hbp).trans hlen
    have hkG : g.regs.rbx.toNat = k := hcounterG
    have hstackG := hstack.frame owned d g caller stop hsp h14 h15 hf hstackOwned
    have hsource (j : Nat) : (payload+g.regs.rsi).toBitVec+BitVec.ofNat 64 j =
        payload.toBitVec+BitVec.ofNat 64 (start+k)+BitVec.ofNat 64 j := by
      rw [UInt64.toBitVec_add,hoffset]
    have hslotG : Mem.loadInt g.dmem (g.regs.rsp.toBitVec-8#64) 8 = some oldCall := by
      rw [hsp,loadInt_frame _ 8 hcopy.memory (fun j hj => Or.inr (Or.inl ⟨j,hj,rfl⟩))]
      exact hslot
    have hspillG : Mem.loadInt g.dmem (g.regs.rsp.toBitVec+8#64) 8 = some oldSpill := by
      rw [hsp,loadInt_frame _ 8 hcopy.memory (fun j hj => Or.inr (Or.inr (Or.inl ⟨j,hj,rfl⟩)))]
      exact hspill
    have hcountG : Mem.loadInt g.dmem pointer.toBitVec 4 = some 1 := by
      have hh := hheaderLoad hf 0 4 (by decide)
      simp only [BitVec.add_zero] at hh
      exact hh.trans hcount
    have hwriteG (j : Nat) (hj : j < B.size-k) : ∃ old : Int, Mem.loadInt g.dmem
        (pointer.toBitVec+BitVec.ofNat 64 k+24#64+BitVec.ofNat 64 j) 1 = some old := by
      obtain ⟨old,hh⟩ := hwrite (k+j) (by omega)
      refine ⟨old,?_⟩
      rw [htail j]
      apply Eq.trans _ hh
      apply loadInt_frame _ 1 hcopy.memory
      intro i hi
      have hz : i = 0 := by omega
      subst i
      simp only [BitVec.add_zero]
      exact Or.inr (Or.inr (Or.inr ⟨k+j,by omega,by omega,rfl⟩))
    refine runsWith_post_mono ?_ (slice_payload_complete execute runtimeOwned available runtime g caller
      base entry stop pointer payload B k a b c z oldCall oldSpill hprepareCode hcallCode hruntime
      hreloadCode hreturnCode (bytesAt_frame hf hprepareOwned hcPrepare)
      (bytesAt_frame hf (by simpa using hcallOwned) hcCall) (bytesAt_frame hf hreloadOwned hcReload)
      (bytesAt_frame hf hreturnOwned hcReturn) ht hs hsEntry
      (fun j hj => Or.inl (hprepareOwned j hj)) (fun j hj => Or.inl (hcallOwned j hj))
      (fun j hj => Or.inl (hreloadOwned j hj)) (fun j hj => Or.inl (hreturnOwned j hj))
      (fun offset ho j hj => by rw [hsp]; exact Or.inl (hstackOwned offset ho j hj))
      (fun j hj => Or.inl (hheaderOwned j hj)) (fun j hj => Or.inr ⟨j,hj,rfl⟩)
      (fun j hj => by rw [hsource]; exact Or.inl (hpayloadOwned j hj))
      (by
        intro p hp i hi
        rw [hsp]
        rcases hp with hp | ⟨j,hj,rfl⟩
        · exact hcallDisjoint p hp i hi
        · exact hheapCall j (by omega) i hi)
      (by
        intro p hp i hi
        rw [hsp]
        rcases hp with hp | ⟨j,hj,rfl⟩
        · exact hspillDisjoint p hp i hi
        · exact hheapSpill j (by omega) i hi)
      (by
        intro p hp j hj
        rw [htail]
        rcases hp with hp | ⟨i,hi,rfl⟩
        · exact hfresh p hp (k+j) (by omega)
        · exact payload_address_ne pointer.toBitVec i (k+j) (by omega) (by omega) (by omega))
      (by intro j hj i hi; rw [htail,hsp]; exact hheapCall (k+j) (by omega) i hi)
      (by intro j hj i hi; rw [htail,hsp]; exact hheapSpill (k+j) (by omega) i hi)
      hslotG hspillG (by simpa only [hsp] using halign)
      (by
        intro e _ hregs
        apply havailable (nearCallData e (base+206))
        · change e.regs.rsp-8 = _
          rw [hregs,hsp]
        · change e.regs.rsi.toBitVec = _
          rw [hregs,UInt64.toBitVec_add,hoffset]
        · change e.regs.rdi.toBitVec = _
          simp only [hregs,UInt64.toBitVec_add,hrcx]
          have hh : g.regs.rbx.toBitVec = BitVec.ofNat 64 k := by rw [←hkG]; simp
          rw [hh]
          rfl
        · change e.regs.rdx.toNat = _
          rw [hregs]
          rw [UInt64.toNat_sub_of_le g.regs.rbp g.regs.rbx
            (show g.regs.rbx.toNat ≤ g.regs.rbp.toNat by omega),hlenG,hkG])
      (by omega) (by rw [hbp]; exact hlen) hcounterG hrcx
      (by rw [h13,loadInt_frame _ 8 hf hmapOwned]; exact hpayload)
      (hmeta.frame hf htagOwned hsizeOwned) hcountG
      ((hheaderLoad hf 6 1 (by decide)).trans hwidth)
      ((hheaderLoad hf 16 8 (by decide)).trans hcapacity)
      halignedPointer hnonnull (by simpa only [hrcx] using hcopied)
      (by
        intro j hj
        rw [hsource]
        apply Eq.trans _ (hreadPayload j hj)
        apply loadInt_frame _ 1 hf
        intro i hi
        have hz : i = 0 := by omega
        subst i
        simpa only [BitVec.add_zero] using hpayloadOwned j hj)
      hwriteG (by simpa only [hsp] using hcontract) hstackG)
    intro t htResult
    refine ⟨ArrayReturn.rebase (caller := { caller with dmem := d.dmem }) (before := g.dmem)
      htResult.1 (fun _ hp => Or.inl hp) hf,htResult.2.1,htResult.2.2.1,htResult.2.2.2.1,
      htResult.2.2.2.2.1,htResult.2.2.2.2.2.1,htResult.2.2.2.2.2.2.1,?_⟩
    exact htResult.2.2.2.2.2.2.2.trans (hheaderLoad hf 4 2 (by decide))

/-- The complete copy body has a uniform bound independent of payload size. -/
theorem slice_copy_complete_bound (start len : Nat) : 20+8*min len (16-start) ≤ 148 := by
  have hmin := Nat.min_le_right len (16-start)
  omega

end Mochi.Machine.Mmap
