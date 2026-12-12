import MochiMmap.SliceAll
import MochiMmap.AllocAbiCall
import MochiMmap.AllocSlots

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The actual allocation CALL and supplied successful Lean runtime allocator
compose with the complete clamped header/copy/return body. -/
theorem slice_vex_alloc_all (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available allocAvailable : MachineData → Prop) (runtime allocator : MachineState → Effects)
    (d caller : MachineData) (base entry allocEntry stop : Int64) (payload : UInt64)
    (B : ByteArray) (start : Nat) (a b c z aa ab ac az : UInt8) (oldAlloc : Int)
    (hallocCode : execute ⟨d,base+53⟩ = stepWith fetchF ⟨d,base+53⟩)
    (hruntimeAlloc : execute ⟨nearCallData d (base+58),allocEntry⟩ = allocator ⟨nearCallData d (base+58),allocEntry⟩)
    (hcAlloc : BytesAt d.dmem (base+53).toBitVec [0xe8,aa,ab,ac,az])
    (htAlloc : allocEntry = base+58+rel32Offset aa ab ac az)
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
    (hs : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ stop) (hsEntry : entry ≠ stop) (hsAlloc : allocEntry ≠ stop)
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
    (hcallDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hspillDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldAlloc)
    (halign : (d.regs.rsp-8).toNat % 16 = 8)
    (hallocAvailable : allocAvailable (nearCallData d (base+58)))
    (hallocContract : AllocAbiContract owned allocAvailable allocEntry allocator)
    (havailable : ∀ (e : MachineData) (pointer : UInt64), e.regs.rsp = d.regs.rsp-8 →
      e.regs.rsi.toBitVec = payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start)) →
      e.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 (min B.size (16-start))+24#64 →
      e.regs.rdx.toNat = B.size-min B.size (16-start) → available e)
    (hbound : start+B.size < 2^63)
    (hstart : d.regs.r12.toNat = start) (hlen : d.regs.rbp.toNat = B.size)
    (hrequested : d.regs.rdi.toNat = B.size+24) (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (hpayload : Mem.loadInt d.dmem d.regs.r13.toBitVec 8 = some payload.toNat)
    (hread : ∀ j, j < min B.size (16-start) → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hreadPayload : ∀ j, j < B.size-min B.size (16-start) → Mem.loadInt d.dmem
      (payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start))+BitVec.ofNat 64 j) 1 =
        some (B[min B.size (16-start)+j]?.getD 0).toNat)
    (hcontract : ∀ pointer : UInt64, MemcpyContract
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
        t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0)
      (36+8*min B.size (16-start)) ⟨d,base+53⟩ := by
  have hcallFrame := nearCallData_memory owned d (base+58) hcallDisjoint
  apply runsWith_fuel_mono (n := (34+8*min B.size (16-start))+2) (by omega)
  refine alloc_abi_call_loaded execute owned allocAvailable allocator d (base+53) allocEntry stop
    aa ab ac az oldAlloc (34+8*min B.size (16-start)) _ hallocCode ?_ hcAlloc ?_
    (hs 53 (by decide)) hsAlloc hslot
    (by simpa only [Int64.add_assoc,show (53+5:Int64)=58 by rfl] using hallocAvailable)
    ?_ hallocContract ?_
  · simpa only [Int64.add_assoc,show (53+5:Int64)=58 by rfl] using hruntimeAlloc
  · simpa only [Int64.add_assoc,show (53+5:Int64)=58 by rfl] using htAlloc
  · simpa only [nearCallData,eqCallData] using halign
  · intro t hpc halloc
    rcases t with ⟨g,pc⟩
    dsimp only at hpc
    simp only [Int64.add_assoc,show (53+5:Int64)=58 by rfl] at hpc
    simp only [Int64.add_assoc,show (53+5:Int64)=58 by rfl] at halloc
    subst pc
    have hrequestedG : (nearCallData d (base+58)).regs.rdi.toNat = B.size+24 := hrequested
    have hframe : ∀ p, owned p → g.dmem.get? p = d.dmem.get? p := by
      intro p hp
      exact (halloc.memory p hp).trans (hcallFrame p hp)
    have hsp : g.regs.rsp = d.regs.rsp := by
      apply UInt64.toBitVec_inj.mp
      have h := halloc.stack
      change g.regs.rsp.toBitVec = (d.regs.rsp-8).toBitVec+8#64 at h
      rw [UInt64.toBitVec_sub] at h
      change g.regs.rsp.toBitVec = d.regs.rsp.toBitVec-8#64+8#64 at h
      simpa only [BitVec.sub_add_cancel] using h
    have h13 : g.regs.r13 = d.regs.r13 := halloc.r13
    have h12 : g.regs.r12 = d.regs.r12 := halloc.r12
    have hbp : g.regs.rbp = d.regs.rbp := halloc.rbp
    have hbx : g.regs.rbx = d.regs.rbx := halloc.rbx
    have hstackG := hstack.frame owned d g caller stop hsp halloc.r14 halloc.r15 hframe hstackOwned
    obtain ⟨⟨oldCount,hcount⟩,⟨oldTag,htag⟩,⟨oldWords,hwords⟩⟩ := halloc.toAllocReturn.header_slots
      (by rw [hrequestedG]; omega)
    obtain ⟨nextCall,hnextCall⟩ := halloc.callSlot
    obtain ⟨nextSpill,hnextSpill⟩ := halloc.spillSlot
    apply runsWith_post_mono (h := slice_vex_all_at execute owned available runtime g caller
      base entry stop g.regs.rax payload B start a b c z nextCall nextSpill oldCount oldTag oldWords
      hheaderCode hsetupCode hloopCode hshortCode hprepareCode hcallCode hruntime hreloadCode hreturnCode
      (bytesAt_frame hframe hheaderOwned hcHeader) (bytesAt_frame hframe hsetupOwned hcSetup)
      (bytesAt_frame hframe hloopOwned hcLoop) (bytesAt_frame hframe hshortOwned hcShort)
      (bytesAt_frame hframe hprepareOwned hcPrepare) (bytesAt_frame hframe (by simpa using hcallOwned) hcCall)
      (bytesAt_frame hframe hreloadOwned hcReload) (bytesAt_frame hframe hreturnOwned hcReturn)
      ht hs hsEntry hheaderOwned hsetupOwned hloopOwned hshortOwned hprepareOwned hcallOwned hreloadOwned hreturnOwned
      (by simpa only [hsp] using hstackOwned) (by simpa only [h13] using hsourceOwned)
      (by simpa only [h13] using hmapOwned) hpayloadOwned
      (fun p hp j hj => halloc.fresh p hp j (by rw [hrequestedG]; exact hj))
      (by simpa only [hsp] using hcallDisjoint) (by simpa only [hsp] using hspillDisjoint)
      (by
        intro j hj i hi
        exact (halloc.heapCallSeparate i hi j (by rw [hrequestedG]; exact hj)).symm)
      (by
        intro j hj i hi
        exact (halloc.heapSpillSeparate i hi j (by rw [hrequestedG]; exact hj)).symm)
      hnextCall hnextSpill (by simpa only [hsp] using halign)
      (by
        intro e hspE hsrc hdest hbytes
        exact havailable e g.regs.rax (by simpa only [hsp] using hspE) hsrc hdest hbytes)
      hbound (by simpa only [h12] using hstart) (by simpa only [hbp] using hlen)
      (by simpa only [hbx] using hcounter) rfl
      (by rw [h13,loadInt_frame _ 8 hframe hmapOwned]; exact hpayload)
      hcount htag hwords halloc.aligned halloc.nonnull
      (by
        intro j hj
        rw [h13]
        apply Eq.trans _ (hread j hj)
        apply loadInt_frame _ 1 hframe
        intro i hi
        have hz : i = 0 := by omega
        subst i
        simpa only [BitVec.add_zero] using hsourceOwned j hj)
      (by
        intro j hj
        apply Eq.trans _ (hreadPayload j hj)
        apply loadInt_frame _ 1 hframe
        intro i hi
        have hz : i = 0 := by omega
        subst i
        simpa only [BitVec.add_zero] using hpayloadOwned j hj)
      (by
        intro j hj
        rw [payload_address_offset]
        exact halloc.storage (j+24) 1 (by rw [hrequestedG]; omega))
      (by simpa only [hsp] using hcontract g.regs.rax) hstackG)
    intro result hr
    refine ⟨ArrayReturn.rebase (caller := { caller with dmem := d.dmem }) (before := g.dmem)
      hr.1 (fun _ hp => hp) hframe,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1⟩

/-- The actual allocation CALL and supplied successful Lean runtime allocator
compose with the complete clamped header/copy/return body. -/
theorem slice_legacy_alloc_all (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available allocAvailable : MachineData → Prop) (runtime allocator : MachineState → Effects)
    (d caller : MachineData) (base entry allocEntry stop : Int64) (payload : UInt64)
    (B : ByteArray) (start : Nat) (a b c z aa ab ac az : UInt8) (oldAlloc : Int)
    (hallocCode : execute ⟨d,base+53⟩ = stepWith fetchF ⟨d,base+53⟩)
    (hruntimeAlloc : execute ⟨nearCallData d (base+58),allocEntry⟩ = allocator ⟨nearCallData d (base+58),allocEntry⟩)
    (hcAlloc : BytesAt d.dmem (base+53).toBitVec [0xe8,aa,ab,ac,az])
    (htAlloc : allocEntry = base+58+rel32Offset aa ab ac az)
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
    (hs : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ stop) (hsEntry : entry ≠ stop) (hsAlloc : allocEntry ≠ stop)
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
    (hcallDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hspillDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldAlloc)
    (halign : (d.regs.rsp-8).toNat % 16 = 8)
    (hallocAvailable : allocAvailable (nearCallData d (base+58)))
    (hallocContract : AllocAbiContract owned allocAvailable allocEntry allocator)
    (havailable : ∀ (e : MachineData) (pointer : UInt64), e.regs.rsp = d.regs.rsp-8 →
      e.regs.rsi.toBitVec = payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start)) →
      e.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 (min B.size (16-start))+24#64 →
      e.regs.rdx.toNat = B.size-min B.size (16-start) → available e)
    (hbound : start+B.size < 2^63)
    (hstart : d.regs.r12.toNat = start) (hlen : d.regs.rbp.toNat = B.size)
    (hrequested : d.regs.rdi.toNat = B.size+24) (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (hpayload : Mem.loadInt d.dmem d.regs.r13.toBitVec 8 = some payload.toNat)
    (hread : ∀ j, j < min B.size (16-start) → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hreadPayload : ∀ j, j < B.size-min B.size (16-start) → Mem.loadInt d.dmem
      (payload.toBitVec+BitVec.ofNat 64 (start+min B.size (16-start))+BitVec.ofNat 64 j) 1 =
        some (B[min B.size (16-start)+j]?.getD 0).toNat)
    (hcontract : ∀ pointer : UInt64, MemcpyContract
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
        t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0)
      (36+8*min B.size (16-start)) ⟨d,base+53⟩ := by
  have hcallFrame := nearCallData_memory owned d (base+58) hcallDisjoint
  apply runsWith_fuel_mono (n := (34+8*min B.size (16-start))+2) (by omega)
  refine alloc_abi_call_loaded execute owned allocAvailable allocator d (base+53) allocEntry stop
    aa ab ac az oldAlloc (34+8*min B.size (16-start)) _ hallocCode ?_ hcAlloc ?_
    (hs 53 (by decide)) hsAlloc hslot
    (by simpa only [Int64.add_assoc,show (53+5:Int64)=58 by rfl] using hallocAvailable)
    ?_ hallocContract ?_
  · simpa only [Int64.add_assoc,show (53+5:Int64)=58 by rfl] using hruntimeAlloc
  · simpa only [Int64.add_assoc,show (53+5:Int64)=58 by rfl] using htAlloc
  · simpa only [nearCallData,eqCallData] using halign
  · intro t hpc halloc
    rcases t with ⟨g,pc⟩
    dsimp only at hpc
    simp only [Int64.add_assoc,show (53+5:Int64)=58 by rfl] at hpc
    simp only [Int64.add_assoc,show (53+5:Int64)=58 by rfl] at halloc
    subst pc
    have hrequestedG : (nearCallData d (base+58)).regs.rdi.toNat = B.size+24 := hrequested
    have hframe : ∀ p, owned p → g.dmem.get? p = d.dmem.get? p := by
      intro p hp
      exact (halloc.memory p hp).trans (hcallFrame p hp)
    have hsp : g.regs.rsp = d.regs.rsp := by
      apply UInt64.toBitVec_inj.mp
      have h := halloc.stack
      change g.regs.rsp.toBitVec = (d.regs.rsp-8).toBitVec+8#64 at h
      rw [UInt64.toBitVec_sub] at h
      change g.regs.rsp.toBitVec = d.regs.rsp.toBitVec-8#64+8#64 at h
      simpa only [BitVec.sub_add_cancel] using h
    have h13 : g.regs.r13 = d.regs.r13 := halloc.r13
    have h12 : g.regs.r12 = d.regs.r12 := halloc.r12
    have hbp : g.regs.rbp = d.regs.rbp := halloc.rbp
    have hbx : g.regs.rbx = d.regs.rbx := halloc.rbx
    have hstackG := hstack.frame owned d g caller stop hsp halloc.r14 halloc.r15 hframe hstackOwned
    obtain ⟨⟨oldCount,hcount⟩,⟨oldTag,htag⟩,⟨oldWords,hwords⟩⟩ := halloc.toAllocReturn.header_slots
      (by rw [hrequestedG]; omega)
    obtain ⟨nextCall,hnextCall⟩ := halloc.callSlot
    obtain ⟨nextSpill,hnextSpill⟩ := halloc.spillSlot
    apply runsWith_post_mono (h := slice_legacy_all_at execute owned available runtime g caller
      base entry stop g.regs.rax payload B start a b c z nextCall nextSpill oldCount oldTag oldWords
      hheaderCode hsetupCode hloopCode hshortCode hprepareCode hcallCode hruntime hreloadCode hreturnCode
      (bytesAt_frame hframe hheaderOwned hcHeader) (bytesAt_frame hframe hsetupOwned hcSetup)
      (bytesAt_frame hframe hloopOwned hcLoop) (bytesAt_frame hframe hshortOwned hcShort)
      (bytesAt_frame hframe hprepareOwned hcPrepare) (bytesAt_frame hframe (by simpa using hcallOwned) hcCall)
      (bytesAt_frame hframe hreloadOwned hcReload) (bytesAt_frame hframe hreturnOwned hcReturn)
      ht hs hsEntry hheaderOwned hsetupOwned hloopOwned hshortOwned hprepareOwned hcallOwned hreloadOwned hreturnOwned
      (by simpa only [hsp] using hstackOwned) (by simpa only [h13] using hsourceOwned)
      (by simpa only [h13] using hmapOwned) hpayloadOwned
      (fun p hp j hj => halloc.fresh p hp j (by rw [hrequestedG]; exact hj))
      (by simpa only [hsp] using hcallDisjoint) (by simpa only [hsp] using hspillDisjoint)
      (by
        intro j hj i hi
        exact (halloc.heapCallSeparate i hi j (by rw [hrequestedG]; exact hj)).symm)
      (by
        intro j hj i hi
        exact (halloc.heapSpillSeparate i hi j (by rw [hrequestedG]; exact hj)).symm)
      hnextCall hnextSpill (by simpa only [hsp] using halign)
      (by
        intro e hspE hsrc hdest hbytes
        exact havailable e g.regs.rax (by simpa only [hsp] using hspE) hsrc hdest hbytes)
      hbound (by simpa only [h12] using hstart) (by simpa only [hbp] using hlen)
      (by simpa only [hbx] using hcounter) rfl
      (by rw [h13,loadInt_frame _ 8 hframe hmapOwned]; exact hpayload)
      hcount htag hwords halloc.aligned halloc.nonnull
      (by
        intro j hj
        rw [h13]
        apply Eq.trans _ (hread j hj)
        apply loadInt_frame _ 1 hframe
        intro i hi
        have hz : i = 0 := by omega
        subst i
        simpa only [BitVec.add_zero] using hsourceOwned j hj)
      (by
        intro j hj
        apply Eq.trans _ (hreadPayload j hj)
        apply loadInt_frame _ 1 hframe
        intro i hi
        have hz : i = 0 := by omega
        subst i
        simpa only [BitVec.add_zero] using hpayloadOwned j hj)
      (by
        intro j hj
        rw [payload_address_offset]
        exact halloc.storage (j+24) 1 (by rw [hrequestedG]; omega))
      (by simpa only [hsp] using hcontract g.regs.rax) hstackG)
    intro result hr
    refine ⟨ArrayReturn.rebase (caller := { caller with dmem := d.dmem }) (before := g.dmem)
      hr.1 (fun _ hp => hp) hframe,hr.2.1,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.2.1,hr.2.2.2.2.2.2.1⟩


end Mochi.Machine.Mmap
