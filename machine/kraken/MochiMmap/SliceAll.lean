import MochiMmap.SliceNonempty
import MochiMmap.SliceZero

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The complete post-allocation helper returns the exact clamped array
for both empty and nonempty byte ranges, with its full header and frame. -/
theorem slice_vex_all_at (execute : MachineState → Effects)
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
    (hbound : start+B.size < 2^63)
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
  by_cases hz : B.size = 0
  · have hB : B = ByteArray.empty := ByteArray.size_eq_zero_iff.mp hz
    have hzero : d.regs.rbp.toBitVec = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [UInt64.toNat_toBitVec,BitVec.toNat_zero,hlen,hz]
    apply runsWith_fuel_mono (n := 16) (by omega)
    apply runsWith_post_mono (h := slice_vex_zero_at execute owned d caller base stop
      hheaderCode hsetupCode hshortCode hcHeader hcSetup hcShort hheaderOwned hsetupOwned hshortOwned
      hstackOwned (by
        intro p hp j hj
        rw [hpointer]
        exact hfresh p hp j (by omega)) (fun pc hp => hs pc (by omega)) hzero
      oldCount oldTag oldWords (by simpa only [hpointer] using hcount)
      (by simpa only [hpointer] using htag) (by simpa only [hpointer] using hwords) hstack)
    intro t ht
    have hptr := ht.2.2.2.2.1.trans hpointer
    refine ⟨?_,ht.2.1,ht.2.2.1,?_,hptr,?_,?_,?_⟩
    · simpa only [hB] using ht.1
    · simpa [hz] using ht.2.2.2.1
    · simpa only [hptr] using halignedPointer
    · simpa only [hptr] using hnonnull
    · simpa only [hpointer] using ht.2.2.2.2.2
  · exact slice_vex_nonempty_at execute owned available runtime d caller base entry stop pointer payload
      B start a b c z oldCall oldSpill oldCount oldTag oldWords hheaderCode hsetupCode hloopCode
      hshortCode hprepareCode hcallCode hruntime hreloadCode hreturnCode hcHeader hcSetup hcLoop
      hcShort hcPrepare hcCall hcReload hcReturn ht hs hsEntry hheaderOwned hsetupOwned hloopOwned
      hshortOwned hprepareOwned hcallOwned hreloadOwned hreturnOwned hstackOwned hsourceOwned hmapOwned
      hpayloadOwned hfresh hcallDisjoint hspillDisjoint hheapCall hheapSpill hslot hspill halign havailable
      hbound (by omega) hstart hlen hcounter hpointer hpayload hcount htag hwords halignedPointer hnonnull
      hread hreadPayload hwrite hcontract hstack

/-- The complete post-allocation helper returns the exact clamped array
for both empty and nonempty byte ranges, with its full header and frame. -/
theorem slice_legacy_all_at (execute : MachineState → Effects)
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
    (hbound : start+B.size < 2^63)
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
  by_cases hz : B.size = 0
  · have hB : B = ByteArray.empty := ByteArray.size_eq_zero_iff.mp hz
    have hzero : d.regs.rbp.toBitVec = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [UInt64.toNat_toBitVec,BitVec.toNat_zero,hlen,hz]
    apply runsWith_fuel_mono (n := 16) (by omega)
    apply runsWith_post_mono (h := slice_legacy_zero_at execute owned d caller base stop
      hheaderCode hsetupCode hshortCode hcHeader hcSetup hcShort hheaderOwned hsetupOwned hshortOwned
      hstackOwned (by
        intro p hp j hj
        rw [hpointer]
        exact hfresh p hp j (by omega)) (fun pc hp => hs pc (by omega)) hzero
      oldCount oldTag oldWords (by simpa only [hpointer] using hcount)
      (by simpa only [hpointer] using htag) (by simpa only [hpointer] using hwords) hstack)
    intro t ht
    have hptr := ht.2.2.2.2.1.trans hpointer
    refine ⟨?_,ht.2.1,ht.2.2.1,?_,hptr,?_,?_,?_⟩
    · simpa only [hB] using ht.1
    · simpa [hz] using ht.2.2.2.1
    · simpa only [hptr] using halignedPointer
    · simpa only [hptr] using hnonnull
    · simpa only [hpointer] using ht.2.2.2.2.2
  · exact slice_legacy_nonempty_at execute owned available runtime d caller base entry stop pointer payload
      B start a b c z oldCall oldSpill oldCount oldTag oldWords hheaderCode hsetupCode hloopCode
      hshortCode hprepareCode hcallCode hruntime hreloadCode hreturnCode hcHeader hcSetup hcLoop
      hcShort hcPrepare hcCall hcReload hcReturn ht hs hsEntry hheaderOwned hsetupOwned hloopOwned
      hshortOwned hprepareOwned hcallOwned hreloadOwned hreturnOwned hstackOwned hsourceOwned hmapOwned
      hpayloadOwned hfresh hcallDisjoint hspillDisjoint hheapCall hheapSpill hslot hspill halign havailable
      hbound (by omega) hstart hlen hcounter hpointer hpayload hcount htag hwords halignedPointer hnonnull
      hread hreadPayload hwrite hcontract hstack

end Mochi.Machine.Mmap
