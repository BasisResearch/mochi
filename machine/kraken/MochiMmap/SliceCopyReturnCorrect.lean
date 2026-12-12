import MochiMmap.SliceCopyReturn
import MochiMmap.SliceReturnEngine

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The complete copy body runs in the actual fetched mixed engine, with the
allocator and memcpy entries supplied by their explicit runtime contracts. -/
theorem slice_copy_complete_concrete (allocEntry : Int64) (allocator : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d caller : MachineData) (base entry stop : Int64) (pointer payload : UInt64)
    (B : ByteArray) (start : Nat) (a b c z : UInt8) (oldCall oldSpill : Int)
    (hcLoop : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (hcShort : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hcPrepare : BytesAt d.dmem (base+176).toBitVec slicePayloadPrefixBytes)
    (hcCall : BytesAt d.dmem (base+201).toBitVec [0xe8,a,b,c,z])
    (hcReload : BytesAt d.dmem (base+206).toBitVec slicePayloadReloadBytes)
    (hcReturn : BytesAt d.dmem (base+211).toBitVec slicePayloadReturnBytes)
    (ht : entry = base+206+rel32Offset a b c z)
    (hs : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ stop) (hsEntry : entry ≠ stop)
    (hallocPC : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ allocEntry)
    (hruntimePC : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ entry)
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
    runsWith (runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime) stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size ∧
        t.data.regs.rax = pointer ∧ t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+4#64) 2 =
          Mem.loadInt d.dmem (pointer.toBitVec+4#64) 2)
      (20+8*min B.size (16-start)) ⟨d,base+128⟩ := by
  let execute := runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime
  have hcode (e : MachineData) (pc : Nat) (hp : pc < 225) :
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩ := by
    change runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime _ = _
    rw [runtimeEngine_code _ entry runtime _ (hruntimePC pc hp)]
    exact runtimeEngine_code _ allocEntry allocator _ (hallocPC pc hp)
  refine slice_copy_complete execute owned available runtime d caller base entry stop pointer payload
    B start a b c z oldCall oldSpill ?_ ?_ ?_ ?_ ?_ ?_ ?_
    hcLoop hcShort hcPrepare hcCall hcReload hcReturn ht hs hsEntry
    hloopOwned hshortOwned hprepareOwned hcallOwned hreloadOwned hreturnOwned hstackOwned hheaderOwned
    hsourceOwned hmapOwned hpayloadOwned hfresh hcallDisjoint hspillDisjoint hheapCall hheapSpill
    hslot hspill halign havailable hbound hnonempty hstart hlen hcounter hpointer hpayload
    hmeta hcount hwidth hcapacity halignedPointer hnonnull hread hreadPayload hwrite hcontract hstack
  · intro e pc hp hc
    rw [hcode e pc (by simp at hp; omega)]
    exact slice_copy_scalar e base pc (by simp at hp; omega) (by simp at hp; omega) hc
  · intro e pc hp hc
    rw [hcode e pc (by simp at hp; omega)]
    exact slice_short_return_scalar e base pc hp hc
  · intro e pc hp hc
    rw [hcode e pc (by simp at hp; omega)]
    exact slice_payload_prefix_scalar e base pc (by simp at hp; omega) (by simp at hp; omega) hc
  · intro e hc
    have he := hcode e 201 (by decide)
    change execute ⟨e,base+201⟩ = stepLegacyVectorUsing fetchF ⟨e,base+201⟩ at he
    rw [he]
    have hfirst : e.dmem.get? (base+201).toBitVec = some 0xe8 := by
      simpa only [BitVec.add_zero,List.getElem!_cons_zero] using hc 0 (by simp)
    generalize hpc : base+201 = actualPC at hfirst ⊢
    exact stepLegacy_nonprefix fetchF ⟨e,actualPC⟩ 0xe8 hfirst
      (by decide) (by decide) (by decide) (by decide)
  · intro e
    exact runtimeEngine_call _ entry runtime ⟨e,entry⟩ rfl
  · intro e hc
    have he := hcode e 206 (by decide)
    change execute ⟨e,base+206⟩ = stepLegacyVectorUsing fetchF ⟨e,base+206⟩ at he
    rw [he]
    exact slice_payload_reload_scalar e base hc
  · intro e pc hp hc
    rw [hcode e pc (by simp at hp; omega)]
    exact slice_payload_return_scalar e base pc hp hc

end Mochi.Machine.Mmap
