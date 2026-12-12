import MochiMmap.SliceCopyReturn
import MochiMmap.HeaderCorrect
import MochiMmap.HeaderPayload
import MochiMmap.SliceSetup

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Every nonempty post-allocation slice initializes its complete header,
executes the saved-header/payload copy body and restores the caller frame. -/
theorem slice_vex_nonempty_at (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d caller : MachineData) (base entry stop : Int64) (pointer payload : UInt64)
    (B : ByteArray) (start : Nat) (a b c z : UInt8) (oldCall oldSpill : Int)
    (oldCount oldTag oldWords : Int)
    (hheaderCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] →
      BytesAt e.dmem (base+58).toBitVec vexHeaderBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩)
    (hsetupCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [90,93,95,98,103,106,117] →
      BytesAt e.dmem (base+90).toBitVec sliceVexSetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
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
    (hcHeader : BytesAt d.dmem (base+58).toBitVec vexHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hcLoop : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (hcShort : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hcPrepare : BytesAt d.dmem (base+176).toBitVec slicePayloadPrefixBytes)
    (hcCall : BytesAt d.dmem (base+201).toBitVec [0xe8,a,b,c,z])
    (hcReload : BytesAt d.dmem (base+206).toBitVec slicePayloadReloadBytes)
    (hcReturn : BytesAt d.dmem (base+211).toBitVec slicePayloadReturnBytes)
    (ht : entry = base+206+rel32Offset a b c z)
    (hs : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ stop) (hsEntry : entry ≠ stop)
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((base+90).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hshortOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hprepareOwned : ∀ j, j < slicePayloadPrefixBytes.length → owned ((base+176).toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((base+201).toBitVec+BitVec.ofNat 64 j))
    (hreloadOwned : ∀ j, j < slicePayloadReloadBytes.length → owned ((base+206).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < slicePayloadReturnBytes.length → owned ((base+211).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < min B.size (16-start) →
      owned (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64))
    (hmapOwned : ∀ j, j < 8 → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 j))
    (hpayloadOwned : ∀ j, j < B.size-min B.size (16-start) →
      owned (payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start))+BitVec.ofNat 64 j))
    (hfresh : ∀ p, owned p → ∀ j, j < B.size+24 →
      p ≠ pointer.toBitVec+BitVec.ofNat 64 j)
    (hcallDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hspillDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
    (hheapCall : ∀ j, j < B.size+24 → ∀ i, i < 8 →
      pointer.toBitVec+BitVec.ofNat 64 j ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hheapSpill : ∀ j, j < B.size+24 → ∀ i, i < 8 →
      pointer.toBitVec+BitVec.ofNat 64 j ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hspill : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 = some oldSpill)
    (halign : (d.regs.rsp-8).toNat % 16 = 8)
    (havailable : ∀ e : MachineData, e.regs.rsp = d.regs.rsp-8 →
      e.regs.rsi.toBitVec = payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start)) →
      e.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 (min B.size (16-start))+24#64 →
      e.regs.rdx.toNat = B.size-min B.size (16-start) → available e)
    (hbound : start+B.size < 2^63) (hnonempty : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hlen : d.regs.rbp.toNat = B.size)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8) (hpointer : d.regs.rax = pointer)
    (hpayload : Mem.loadInt d.dmem d.regs.r13.toBitVec 8 = some payload.toNat)
    (hcount : Mem.loadInt d.dmem pointer.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (pointer.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (pointer.toBitVec+8#64) 16 = some oldWords)
    (halignedPointer : pointer.toNat % 8 = 0) (hnonnull : pointer ≠ 0)
    (hread : ∀ j, j < min B.size (16-start) → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hreadPayload : ∀ j, j < B.size-min B.size (16-start) → Mem.loadInt d.dmem
      (payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start))+BitVec.ofNat 64 j) 1 =
        some (B[min B.size (16-start)+j]?.getD 0).toNat)
    (hwrite : ∀ j, j < B.size → ∃ old : Int, Mem.loadInt d.dmem
      (pointer.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some old)
    (hcontract : MemcpyContract
      (fun p => ((owned p ∨ ∃ j, j < 24 ∧ p = pointer.toBitVec+BitVec.ofNat 64 j) ∨
        ∃ j, j < min B.size (16-start) ∧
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
      (34+8*min B.size (16-start)) ⟨d,base+58⟩ := by
  let k := min B.size (16-start)
  let headerResources : BitVec 64 → Prop := fun p => owned p ∨
    (∃ j, j < 8 ∧ p = d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j) ∨
    (∃ j, j < 8 ∧ p = d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j) ∨
    ∃ j, j < B.size ∧ p = pointer.toBitVec+BitVec.ofNat 64 j+24#64
  let copyOwned : BitVec 64 → Prop := fun p => owned p ∨ ∃ j, j < 24 ∧
    p = pointer.toBitVec+BitVec.ofNat 64 j
  have hstartWord : d.regs.r12.toBitVec = BitVec.ofNat 64 start := by rw [←hstart]; simp
  have hnonzero : d.regs.rbp.toBitVec ≠ 0#64 := by
    intro hz
    have h := congrArg BitVec.toNat hz
    simp only [UInt64.toNat_toBitVec,BitVec.toNat_zero] at h
    omega
  apply runsWith_fuel_mono (n := ((20+8*k)+7)+7) (by omega)
  refine vex_header_continue execute headerResources d base stop ((20+8*k)+7) _ hheaderCode hcHeader
    (fun j hj => Or.inl (hheaderOwned j hj)) ?_
    (fun pc hp => hs pc (by simp at hp; omega)) oldCount oldTag oldWords
    (by simpa only [hpointer] using hcount) (by simpa only [hpointer] using htag)
    (by simpa only [hpointer] using hwords) ?_
  · intro p hp j hj
    rw [hpointer]
    rcases hp with hp | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact hfresh p hp j (by omega)
    · exact (hheapCall j (by omega) i hi).symm
    · exact (hheapSpill j (by omega) i hi).symm
    · rw [payload_address_offset]
      exact offset_address_ne pointer.toBitVec (i+24) j (by omega) (by omega) (by omega)
  · intro e hmem hregs _ _ hframe
    have hfields := initialized_header_layout d.dmem d.regs.rax d.regs.rbp.toBitVec B hlen.symm
    dsimp only at hfields
    rw [←hmem,hpointer] at hfields
    refine slice_vex_setup_nonempty execute e base stop (20+8*k) _ hsetupCode
      (bytesAt_frame hframe (fun j hj => Or.inl (hsetupOwned j hj)) hcSetup)
      (fun pc hp => hs pc (by simp at hp; omega))
      (by simpa only [hregs] using hnonzero) (by simpa only [hregs] using hcounter) ?_
    intro f hfmem _ hfregs
    have hframeF : ∀ p, headerResources p → f.dmem.get? p = d.dmem.get? p := by
      simpa only [hfmem] using hframe
    have hf : ∀ p, owned p → f.dmem.get? p = d.dmem.get? p := fun p hp => hframeF p (Or.inl hp)
    have hrcx : f.regs.rcx = pointer := by rw [hfregs,hregs]; exact hpointer
    have hsp : f.regs.rsp = d.regs.rsp := by rw [hfregs,hregs]
    have h14 : f.regs.r14 = d.regs.r14 := by rw [hfregs,hregs]
    have h15 : f.regs.r15 = d.regs.r15 := by rw [hfregs,hregs]
    have h13 : f.regs.r13 = d.regs.r13 := by rw [hfregs,hregs]
    have hsourceAddr (j : Nat) : f.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64 =
        d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64 := by
      simp only [hfregs,hregs,UInt64.toBitVec_add,hstartWord,BitVec.ofNat_add,BitVec.add_assoc]
    have hfieldsF := hfields
    rw [←hfmem] at hfieldsF
    have hclassF := initialized_header_runtime_meta d.dmem d.regs.rax.toBitVec d.regs.rbp.toBitVec
    dsimp only at hclassF
    rw [←hmem,←hfmem,hpointer] at hclassF
    have hstackF := hstack.frame owned d f caller stop hsp h14 h15 hf hstackOwned
    have hslotF : Mem.loadInt f.dmem (f.regs.rsp.toBitVec-8#64) 8 = some oldCall := by
      rw [hsp,loadInt_frame _ 8 hframeF (fun j hj => Or.inr (Or.inl ⟨j,hj,rfl⟩))]
      exact hslot
    have hspillF : Mem.loadInt f.dmem (f.regs.rsp.toBitVec+8#64) 8 = some oldSpill := by
      rw [hsp,loadInt_frame _ 8 hframeF (fun j hj => Or.inr (Or.inr (Or.inl ⟨j,hj,rfl⟩)))]
      exact hspill
    refine runsWith_post_mono ?_ (slice_copy_complete execute copyOwned available runtime f caller
      base entry stop pointer payload B start a b c z oldCall oldSpill
      hloopCode hshortCode hprepareCode hcallCode hruntime hreloadCode hreturnCode
      (bytesAt_frame hf hloopOwned hcLoop) (bytesAt_frame hf hshortOwned hcShort)
      (bytesAt_frame hf hprepareOwned hcPrepare) (bytesAt_frame hf (by simpa using hcallOwned) hcCall)
      (bytesAt_frame hf hreloadOwned hcReload) (bytesAt_frame hf hreturnOwned hcReturn) ht hs hsEntry
      (fun j hj => Or.inl (hloopOwned j hj)) (fun j hj => Or.inl (hshortOwned j hj))
      (fun j hj => Or.inl (hprepareOwned j hj)) (fun j hj => Or.inl (hcallOwned j hj))
      (fun j hj => Or.inl (hreloadOwned j hj)) (fun j hj => Or.inl (hreturnOwned j hj))
      (fun offset ho j hj => by rw [hsp]; exact Or.inl (hstackOwned offset ho j hj))
      (fun j hj => Or.inr ⟨j,hj,rfl⟩)
      (fun j hj => by rw [hsourceAddr]; exact Or.inl (hsourceOwned j hj))
      (by simpa only [h13] using fun j hj => Or.inl (hmapOwned j hj))
      (fun j hj => Or.inl (hpayloadOwned j hj))
      (by
        intro p hp j hj
        rw [payload_address_offset]
        rcases hp with hp | ⟨i,hi,rfl⟩
        · exact hfresh p hp (j+24) (by omega)
        · exact offset_address_ne pointer.toBitVec i (j+24) (by omega) (by omega) (by omega))
      (by
        intro p hp j hj
        rw [hsp]
        rcases hp with hp | ⟨i,hi,rfl⟩
        · exact hcallDisjoint p hp j hj
        · exact hheapCall i (by omega) j hj)
      (by
        intro p hp j hj
        rw [hsp]
        rcases hp with hp | ⟨i,hi,rfl⟩
        · exact hspillDisjoint p hp j hj
        · exact hheapSpill i (by omega) j hj)
      (by intro j hj i hi; rw [payload_address_offset,hsp]; exact hheapCall (j+24) (by omega) i hi)
      (by intro j hj i hi; rw [payload_address_offset,hsp]; exact hheapSpill (j+24) (by omega) i hi)
      hslotF hspillF (by simpa only [hsp] using halign)
      (by
        intro g hg hsrc hdest hbytes
        exact havailable g (by simpa only [hsp] using hg) hsrc hdest hbytes)
      hbound hnonempty (by simpa only [hfregs,hregs] using hstart)
      (by simpa only [hfregs,hregs] using hlen) (by rw [hfregs]; rfl) hrcx
      (by rw [h13,loadInt_frame _ 8 hf hmapOwned]; exact hpayload)
      hfieldsF.1 hfieldsF.2.1 hfieldsF.2.2.1 hfieldsF.2.2.2 halignedPointer hnonnull
      (by
        intro j hj
        rw [hsourceAddr]
        apply Eq.trans _ (hread j hj)
        apply loadInt_frame _ 1 hf
        intro i hi
        have hz : i = 0 := by omega
        subst i
        simpa only [BitVec.add_zero] using hsourceOwned j hj)
      (by
        intro j hj
        apply Eq.trans _ (hreadPayload j hj)
        apply loadInt_frame _ 1 hf
        intro i hi
        have hz : i = 0 := by omega
        subst i
        simpa only [BitVec.add_zero] using hpayloadOwned j hj)
      (by
        intro j hj
        obtain ⟨old,hh⟩ := hwrite j hj
        refine ⟨old,?_⟩
        apply Eq.trans _ hh
        apply loadInt_frame _ 1 hframeF
        intro i hi
        have hz : i = 0 := by omega
        subst i
        simp only [BitVec.add_zero]
        exact Or.inr (Or.inr (Or.inr ⟨j,hj,rfl⟩)))
      (by simpa only [copyOwned,hsp] using hcontract) hstackF)
    intro t htResult
    refine ⟨ArrayReturn.rebase (caller := { caller with dmem := d.dmem }) (before := f.dmem)
      htResult.1 (fun _ hp => Or.inl hp) hf,htResult.2.1,htResult.2.2.1,htResult.2.2.2.1,
      htResult.2.2.2.2.1,htResult.2.2.2.2.2.1,htResult.2.2.2.2.2.2.1,?_⟩
    exact htResult.2.2.2.2.2.2.2.trans hclassF

/-- Every nonempty post-allocation slice initializes its complete header,
executes the saved-header/payload copy body and restores the caller frame. -/
theorem slice_legacy_nonempty_at (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d caller : MachineData) (base entry stop : Int64) (pointer payload : UInt64)
    (B : ByteArray) (start : Nat) (a b c z : UInt8) (oldCall oldSpill : Int)
    (oldCount oldTag oldWords : Int)
    (hheaderCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] →
      BytesAt e.dmem (base+58).toBitVec legacyHeaderBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩)
    (hsetupCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [89,92,94,97,102,106,117] →
      BytesAt e.dmem (base+89).toBitVec sliceLegacySetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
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
    (hcHeader : BytesAt d.dmem (base+58).toBitVec legacyHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hcLoop : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (hcShort : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hcPrepare : BytesAt d.dmem (base+176).toBitVec slicePayloadPrefixBytes)
    (hcCall : BytesAt d.dmem (base+201).toBitVec [0xe8,a,b,c,z])
    (hcReload : BytesAt d.dmem (base+206).toBitVec slicePayloadReloadBytes)
    (hcReturn : BytesAt d.dmem (base+211).toBitVec slicePayloadReturnBytes)
    (ht : entry = base+206+rel32Offset a b c z)
    (hs : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ stop) (hsEntry : entry ≠ stop)
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((base+89).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hshortOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hprepareOwned : ∀ j, j < slicePayloadPrefixBytes.length → owned ((base+176).toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((base+201).toBitVec+BitVec.ofNat 64 j))
    (hreloadOwned : ∀ j, j < slicePayloadReloadBytes.length → owned ((base+206).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < slicePayloadReturnBytes.length → owned ((base+211).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < min B.size (16-start) →
      owned (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64))
    (hmapOwned : ∀ j, j < 8 → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 j))
    (hpayloadOwned : ∀ j, j < B.size-min B.size (16-start) →
      owned (payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start))+BitVec.ofNat 64 j))
    (hfresh : ∀ p, owned p → ∀ j, j < B.size+24 →
      p ≠ pointer.toBitVec+BitVec.ofNat 64 j)
    (hcallDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hspillDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
    (hheapCall : ∀ j, j < B.size+24 → ∀ i, i < 8 →
      pointer.toBitVec+BitVec.ofNat 64 j ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 i)
    (hheapSpill : ∀ j, j < B.size+24 → ∀ i, i < 8 →
      pointer.toBitVec+BitVec.ofNat 64 j ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 i)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCall)
    (hspill : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 = some oldSpill)
    (halign : (d.regs.rsp-8).toNat % 16 = 8)
    (havailable : ∀ e : MachineData, e.regs.rsp = d.regs.rsp-8 →
      e.regs.rsi.toBitVec = payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start)) →
      e.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 (min B.size (16-start))+24#64 →
      e.regs.rdx.toNat = B.size-min B.size (16-start) → available e)
    (hbound : start+B.size < 2^63) (hnonempty : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hlen : d.regs.rbp.toNat = B.size)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8) (hpointer : d.regs.rax = pointer)
    (hpayload : Mem.loadInt d.dmem d.regs.r13.toBitVec 8 = some payload.toNat)
    (hcount : Mem.loadInt d.dmem pointer.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (pointer.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (pointer.toBitVec+8#64) 16 = some oldWords)
    (halignedPointer : pointer.toNat % 8 = 0) (hnonnull : pointer ≠ 0)
    (hread : ∀ j, j < min B.size (16-start) → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hreadPayload : ∀ j, j < B.size-min B.size (16-start) → Mem.loadInt d.dmem
      (payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start))+BitVec.ofNat 64 j) 1 =
        some (B[min B.size (16-start)+j]?.getD 0).toNat)
    (hwrite : ∀ j, j < B.size → ∃ old : Int, Mem.loadInt d.dmem
      (pointer.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some old)
    (hcontract : MemcpyContract
      (fun p => ((owned p ∨ ∃ j, j < 24 ∧ p = pointer.toBitVec+BitVec.ofNat 64 j) ∨
        ∃ j, j < min B.size (16-start) ∧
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
      (34+8*min B.size (16-start)) ⟨d,base+58⟩ := by
  let k := min B.size (16-start)
  let headerResources : BitVec 64 → Prop := fun p => owned p ∨
    (∃ j, j < 8 ∧ p = d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j) ∨
    (∃ j, j < 8 ∧ p = d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j) ∨
    ∃ j, j < B.size ∧ p = pointer.toBitVec+BitVec.ofNat 64 j+24#64
  let copyOwned : BitVec 64 → Prop := fun p => owned p ∨ ∃ j, j < 24 ∧
    p = pointer.toBitVec+BitVec.ofNat 64 j
  have hstartWord : d.regs.r12.toBitVec = BitVec.ofNat 64 start := by rw [←hstart]; simp
  have hnonzero : d.regs.rbp.toBitVec ≠ 0#64 := by
    intro hz
    have h := congrArg BitVec.toNat hz
    simp only [UInt64.toNat_toBitVec,BitVec.toNat_zero] at h
    omega
  apply runsWith_fuel_mono (n := ((20+8*k)+7)+7) (by omega)
  refine legacy_header_continue execute headerResources d base stop ((20+8*k)+7) _ hheaderCode hcHeader
    (fun j hj => Or.inl (hheaderOwned j hj)) ?_
    (fun pc hp => hs pc (by simp at hp; omega)) oldCount oldTag oldWords
    (by simpa only [hpointer] using hcount) (by simpa only [hpointer] using htag)
    (by simpa only [hpointer] using hwords) ?_
  · intro p hp j hj
    rw [hpointer]
    rcases hp with hp | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · exact hfresh p hp j (by omega)
    · exact (hheapCall j (by omega) i hi).symm
    · exact (hheapSpill j (by omega) i hi).symm
    · rw [payload_address_offset]
      exact offset_address_ne pointer.toBitVec (i+24) j (by omega) (by omega) (by omega)
  · intro e hmem hregs _ _ hframe
    have hfields := initialized_header_layout d.dmem d.regs.rax d.regs.rbp.toBitVec B hlen.symm
    dsimp only at hfields
    rw [←hmem,hpointer] at hfields
    refine slice_legacy_setup_nonempty execute e base stop (20+8*k) _ hsetupCode
      (bytesAt_frame hframe (fun j hj => Or.inl (hsetupOwned j hj)) hcSetup)
      (fun pc hp => hs pc (by simp at hp; omega))
      (by simpa only [hregs] using hnonzero) (by simpa only [hregs] using hcounter) ?_
    intro f hfmem _ hfregs
    have hframeF : ∀ p, headerResources p → f.dmem.get? p = d.dmem.get? p := by
      simpa only [hfmem] using hframe
    have hf : ∀ p, owned p → f.dmem.get? p = d.dmem.get? p := fun p hp => hframeF p (Or.inl hp)
    have hrcx : f.regs.rcx = pointer := by rw [hfregs,hregs]; exact hpointer
    have hsp : f.regs.rsp = d.regs.rsp := by rw [hfregs,hregs]
    have h14 : f.regs.r14 = d.regs.r14 := by rw [hfregs,hregs]
    have h15 : f.regs.r15 = d.regs.r15 := by rw [hfregs,hregs]
    have h13 : f.regs.r13 = d.regs.r13 := by rw [hfregs,hregs]
    have hsourceAddr (j : Nat) : f.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64 =
        d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64 := by
      simp only [hfregs,hregs,UInt64.toBitVec_add,hstartWord,BitVec.ofNat_add,BitVec.add_assoc]
    have hfieldsF := hfields
    rw [←hfmem] at hfieldsF
    have hclassF := initialized_header_runtime_meta d.dmem d.regs.rax.toBitVec d.regs.rbp.toBitVec
    dsimp only at hclassF
    rw [←hmem,←hfmem,hpointer] at hclassF
    have hstackF := hstack.frame owned d f caller stop hsp h14 h15 hf hstackOwned
    have hslotF : Mem.loadInt f.dmem (f.regs.rsp.toBitVec-8#64) 8 = some oldCall := by
      rw [hsp,loadInt_frame _ 8 hframeF (fun j hj => Or.inr (Or.inl ⟨j,hj,rfl⟩))]
      exact hslot
    have hspillF : Mem.loadInt f.dmem (f.regs.rsp.toBitVec+8#64) 8 = some oldSpill := by
      rw [hsp,loadInt_frame _ 8 hframeF (fun j hj => Or.inr (Or.inr (Or.inl ⟨j,hj,rfl⟩)))]
      exact hspill
    refine runsWith_post_mono ?_ (slice_copy_complete execute copyOwned available runtime f caller
      base entry stop pointer payload B start a b c z oldCall oldSpill
      hloopCode hshortCode hprepareCode hcallCode hruntime hreloadCode hreturnCode
      (bytesAt_frame hf hloopOwned hcLoop) (bytesAt_frame hf hshortOwned hcShort)
      (bytesAt_frame hf hprepareOwned hcPrepare) (bytesAt_frame hf (by simpa using hcallOwned) hcCall)
      (bytesAt_frame hf hreloadOwned hcReload) (bytesAt_frame hf hreturnOwned hcReturn) ht hs hsEntry
      (fun j hj => Or.inl (hloopOwned j hj)) (fun j hj => Or.inl (hshortOwned j hj))
      (fun j hj => Or.inl (hprepareOwned j hj)) (fun j hj => Or.inl (hcallOwned j hj))
      (fun j hj => Or.inl (hreloadOwned j hj)) (fun j hj => Or.inl (hreturnOwned j hj))
      (fun offset ho j hj => by rw [hsp]; exact Or.inl (hstackOwned offset ho j hj))
      (fun j hj => Or.inr ⟨j,hj,rfl⟩)
      (fun j hj => by rw [hsourceAddr]; exact Or.inl (hsourceOwned j hj))
      (by simpa only [h13] using fun j hj => Or.inl (hmapOwned j hj))
      (fun j hj => Or.inl (hpayloadOwned j hj))
      (by
        intro p hp j hj
        rw [payload_address_offset]
        rcases hp with hp | ⟨i,hi,rfl⟩
        · exact hfresh p hp (j+24) (by omega)
        · exact offset_address_ne pointer.toBitVec i (j+24) (by omega) (by omega) (by omega))
      (by
        intro p hp j hj
        rw [hsp]
        rcases hp with hp | ⟨i,hi,rfl⟩
        · exact hcallDisjoint p hp j hj
        · exact hheapCall i (by omega) j hj)
      (by
        intro p hp j hj
        rw [hsp]
        rcases hp with hp | ⟨i,hi,rfl⟩
        · exact hspillDisjoint p hp j hj
        · exact hheapSpill i (by omega) j hj)
      (by intro j hj i hi; rw [payload_address_offset,hsp]; exact hheapCall (j+24) (by omega) i hi)
      (by intro j hj i hi; rw [payload_address_offset,hsp]; exact hheapSpill (j+24) (by omega) i hi)
      hslotF hspillF (by simpa only [hsp] using halign)
      (by
        intro g hg hsrc hdest hbytes
        exact havailable g (by simpa only [hsp] using hg) hsrc hdest hbytes)
      hbound hnonempty (by simpa only [hfregs,hregs] using hstart)
      (by simpa only [hfregs,hregs] using hlen) (by rw [hfregs]; rfl) hrcx
      (by rw [h13,loadInt_frame _ 8 hf hmapOwned]; exact hpayload)
      hfieldsF.1 hfieldsF.2.1 hfieldsF.2.2.1 hfieldsF.2.2.2 halignedPointer hnonnull
      (by
        intro j hj
        rw [hsourceAddr]
        apply Eq.trans _ (hread j hj)
        apply loadInt_frame _ 1 hf
        intro i hi
        have hz : i = 0 := by omega
        subst i
        simpa only [BitVec.add_zero] using hsourceOwned j hj)
      (by
        intro j hj
        apply Eq.trans _ (hreadPayload j hj)
        apply loadInt_frame _ 1 hf
        intro i hi
        have hz : i = 0 := by omega
        subst i
        simpa only [BitVec.add_zero] using hpayloadOwned j hj)
      (by
        intro j hj
        obtain ⟨old,hh⟩ := hwrite j hj
        refine ⟨old,?_⟩
        apply Eq.trans _ hh
        apply loadInt_frame _ 1 hframeF
        intro i hi
        have hz : i = 0 := by omega
        subst i
        simp only [BitVec.add_zero]
        exact Or.inr (Or.inr (Or.inr ⟨j,hj,rfl⟩)))
      (by simpa only [copyOwned,hsp] using hcontract) hstackF)
    intro t htResult
    refine ⟨ArrayReturn.rebase (caller := { caller with dmem := d.dmem }) (before := f.dmem)
      htResult.1 (fun _ hp => Or.inl hp) hf,htResult.2.1,htResult.2.2.1,htResult.2.2.2.1,
      htResult.2.2.2.2.1,htResult.2.2.2.2.2.1,htResult.2.2.2.2.2.2.1,?_⟩
    exact htResult.2.2.2.2.2.2.2.trans hclassF


/-- Header initialization, copy setup and the complete copy body have a
uniform bound independent of the mapped payload size. -/
theorem slice_nonempty_complete_bound (start len : Nat) : 34+8*min len (16-start) ≤ 162 := by
  have hmin := Nat.min_le_right len (16-start)
  omega

end Mochi.Machine.Mmap
