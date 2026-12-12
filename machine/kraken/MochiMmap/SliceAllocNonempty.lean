import MochiMmap.SliceAllocAll

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The earlier nonempty statement follows from complete clamped-slice execution. -/
theorem slice_vex_alloc_nonempty (execute : MachineState → Effects)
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
    (hbound : start+B.size < 2^63) (hnonempty : 0 < B.size)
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
  exact slice_vex_alloc_all execute owned available allocAvailable runtime allocator d caller base entry allocEntry
    stop payload B start a b c z aa ab ac az oldAlloc hallocCode hruntimeAlloc hcAlloc htAlloc hheaderCode
    hsetupCode hloopCode hshortCode hprepareCode hcallCode hruntime hreloadCode hreturnCode hcHeader hcSetup
    hcLoop hcShort hcPrepare hcCall hcReload hcReturn ht hs hsEntry hsAlloc hheaderOwned hsetupOwned
    hloopOwned hshortOwned hprepareOwned hcallOwned hreloadOwned hreturnOwned hstackOwned hsourceOwned
    hmapOwned hpayloadOwned hcallDisjoint hspillDisjoint hslot halign hallocAvailable hallocContract
    havailable hbound hstart hlen hrequested hcounter hpayload hread hreadPayload hcontract hstack

/-- The earlier nonempty statement follows from complete clamped-slice execution. -/
theorem slice_legacy_alloc_nonempty (execute : MachineState → Effects)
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
    (hbound : start+B.size < 2^63) (hnonempty : 0 < B.size)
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
  exact slice_legacy_alloc_all execute owned available allocAvailable runtime allocator d caller base entry allocEntry
    stop payload B start a b c z aa ab ac az oldAlloc hallocCode hruntimeAlloc hcAlloc htAlloc hheaderCode
    hsetupCode hloopCode hshortCode hprepareCode hcallCode hruntime hreloadCode hreturnCode hcHeader hcSetup
    hcLoop hcShort hcPrepare hcCall hcReload hcReturn ht hs hsEntry hsAlloc hheaderOwned hsetupOwned
    hloopOwned hshortOwned hprepareOwned hcallOwned hreloadOwned hreturnOwned hstackOwned hsourceOwned
    hmapOwned hpayloadOwned hcallDisjoint hspillDisjoint hslot halign hallocAvailable hallocContract
    havailable hbound hstart hlen hrequested hcounter hpayload hread hreadPayload hcontract hstack

/-- The actual allocator CALL, supplied allocator and complete nonempty
header/copy/return body have a uniform instruction/summary bound. -/
theorem slice_alloc_nonempty_bound (start len : Nat) : 36+8*min len (16-start) ≤ 164 := by
  have hmin := Nat.min_le_right len (16-start)
  omega

end Mochi.Machine.Mmap
