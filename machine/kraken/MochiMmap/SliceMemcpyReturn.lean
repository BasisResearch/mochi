import MochiMmap.SliceMemcpy
import MochiMmap.ArrayMemcpy
import MochiMmap.SavedStack
import MochiMmap.ArrayReturn

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The actual payload CALL, supplied memcpy, reload and complete epilogue
return the exact completed array, its full header and the original frame. -/
theorem slice_memcpy_returns (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (available : MachineData → Prop) (runtime : MachineState → Effects)
    (d caller : MachineData) (base entry stop : Int64) (pointer : UInt64) (B : ByteArray) (k : Nat)
    (a b c z : UInt8) (oldCallSlot spillWord : Int)
    (hcallCode : execute ⟨d,base+201⟩ = stepWith fetchF ⟨d,base+201⟩)
    (hruntime : execute ⟨nearCallData d (base+206),entry⟩ = runtime ⟨nearCallData d (base+206),entry⟩)
    (hreloadCode : ∀ r : MachineData, BytesAt r.dmem (base+206).toBitVec slicePayloadReloadBytes →
      execute ⟨r,base+206⟩ = stepWith fetchF ⟨r,base+206⟩)
    (hreturnCode : ∀ r : MachineData, ∀ pc : Nat, pc ∈ [211,215,216,217,220,222,224] →
      BytesAt r.dmem (base+211).toBitVec slicePayloadReturnBytes →
      execute ⟨r,base+.ofNat pc⟩ = stepWith fetchF ⟨r,base+.ofNat pc⟩)
    (hcCall : BytesAt d.dmem (base+201).toBitVec [0xe8,a,b,c,z])
    (ht : entry = base+206+rel32Offset a b c z)
    (hcReload : BytesAt (nearCallData d (base+206)).dmem (base+206).toBitVec slicePayloadReloadBytes)
    (hcReturn : BytesAt d.dmem (base+211).toBitVec slicePayloadReturnBytes)
    (hsCall : base+201 ≠ stop) (hsEntry : entry ≠ stop) (hsReload : base+206 ≠ stop)
    (hsReturn : ∀ pc : Nat, pc ∈ [211,215,216,217,220,222,224] → base+.ofNat pc ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCallSlot)
    (hcallDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (havailable : available (nearCallData d (base+206)))
    (halign : (nearCallData d (base+206)).regs.rsp.toNat % 16 = 8)
    (hreloadOwned : ∀ j, j < slicePayloadReloadBytes.length → owned ((base+206).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < slicePayloadReturnBytes.length → owned ((base+211).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hspill : Mem.loadInt (nearCallData d (base+206)).dmem (d.regs.rsp.toBitVec+8#64) 8 = some spillWord)
    (hspillPointer : BitVec.ofInt 64 spillWord = pointer.toBitVec)
    (hspillOwned : ∀ j, j < 8 → owned (d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < 24 → owned (pointer.toBitVec+BitVec.ofNat 64 j))
    (hprefixOwned : ∀ j, j < k → owned (pointer.toBitVec+BitVec.ofNat 64 j+24#64))
    (hk : k ≤ B.size) (hlen : d.regs.rdx.toNat = B.size-k)
    (hdest : d.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 k+24#64)
    (hmeta : ByteArrayMeta d.dmem pointer B)
    (hcount : Mem.loadInt d.dmem pointer.toBitVec 4 = some 1)
    (hwidth : Mem.loadInt d.dmem (pointer.toBitVec+6#64) 1 = some 1)
    (hcapacity : Mem.loadInt d.dmem (pointer.toBitVec+16#64) 8 = some B.size)
    (halignedPointer : pointer.toNat % 8 = 0) (hnonnull : pointer ≠ 0)
    (hprefix : ∀ j, j < k → Mem.loadInt d.dmem
      (pointer.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some (B[j]?.getD 0).toNat)
    (hread : ∀ j, j < d.regs.rdx.toNat → Mem.loadInt (nearCallData d (base+206)).dmem
      (d.regs.rsi.toBitVec+BitVec.ofNat 64 j) 1 = some (B[k+j]?.getD 0).toNat)
    (hwrite : ∀ j, j < d.regs.rdx.toNat → ∃ old : Int, Mem.loadInt (nearCallData d (base+206)).dmem
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 j) 1 = some old)
    (hseparate : ∀ i, i < d.regs.rdx.toNat → ∀ j, j < d.regs.rdx.toNat →
      d.regs.rsi.toBitVec+BitVec.ofNat 64 i ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j)
    (hprotected : ∀ p, owned p → ∀ j, j < d.regs.rdx.toNat →
      p ≠ d.regs.rdi.toBitVec+BitVec.ofNat 64 j)
    (hcontract : MemcpyContract owned available entry runtime) (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size ∧
        t.data.regs.rax = pointer ∧ t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+4#64) 2 =
          Mem.loadInt d.dmem (pointer.toBitVec+4#64) 2)
      10 ⟨d,base+201⟩ := by
  have hcallFrame := nearCallData_memory owned d (base+206) hcallDisjoint
  have hheaderLoad {before after : DataMem}
      (hframe : ∀ p, owned p → after.get? p = before.get? p)
      (offset width : Nat) (hfit : offset+width ≤ 24) :
      Mem.loadInt after (pointer.toBitVec+BitVec.ofNat 64 offset) width =
        Mem.loadInt before (pointer.toBitVec+BitVec.ofNat 64 offset) width := by
    apply loadInt_frame _ _ hframe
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
  have hmetaCall := hmeta.frame hcallFrame htagOwned hsizeOwned
  have hprefixCall (j : Nat) (hj : j < k) : Mem.loadInt (nearCallData d (base+206)).dmem
      (pointer.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some (B[j]?.getD 0).toNat := by
    have hload := loadInt_frame (pointer.toBitVec+BitVec.ofNat 64 j+24#64) 1 hcallFrame
      (fun index hi => by
        have hi0 : index = 0 := by omega
        subst index
        simpa only [BitVec.add_zero] using hprefixOwned j hj)
    exact hload.trans (hprefix j hj)
  refine slice_memcpy_loaded execute owned available runtime d base entry stop a b c z oldCallSlot spillWord
    (fun j => B[k+j]?.getD 0) 7 _ hcallCode hruntime hreloadCode hcCall ht hsCall hsEntry hsReload hslot
    havailable halign hcReload hreloadOwned hspill hspillOwned hread hwrite hseparate hprotected hcontract ?_
  intro e hcopy hpointer
  have hptr : e.regs.rcx = pointer := UInt64.toBitVec_inj.mp (hpointer.trans hspillPointer)
  have hframe : ∀ p, owned p → e.dmem.get? p = d.dmem.get? p := by
    intro p hp
    exact (hcopy.memory p hp).trans (hcallFrame p hp)
  have hsp : e.regs.rsp = d.regs.rsp := by
    apply UInt64.toBitVec_inj.mp
    have h := hcopy.stack
    change e.regs.rsp.toBitVec = (d.regs.rsp-8).toBitVec+8#64 at h
    rw [UInt64.toBitVec_sub] at h
    change e.regs.rsp.toBitVec = d.regs.rsp.toBitVec-8#64+8#64 at h
    simpa only [BitVec.sub_add_cancel] using h
  have h14 : e.regs.r14 = d.regs.r14 := hcopy.r14
  have h15 : e.regs.r15 = d.regs.r15 := hcopy.r15
  have hstackE := hstack.frame owned d e caller stop hsp h14 h15 hframe hstackOwned
  have harray := memcpy_array_complete owned (nearCallData d (base+206)) ⟨e,base+211⟩ pointer B k
    hk hlen hdest hmetaCall htagOwned hsizeOwned hprefixOwned hprefixCall hcopy
  have hcountE : Mem.loadInt e.dmem pointer.toBitVec 4 = some 1 := by
    have h := hheaderLoad hframe 0 4 (by decide)
    simp only [BitVec.add_zero] at h
    exact h.trans hcount
  have hwidthE := (hheaderLoad hframe 6 1 (by decide)).trans hwidth
  have hcapacityE := (hheaderLoad hframe 16 8 (by decide)).trans hcapacity
  have hclassE := hheaderLoad hframe 4 2 (by decide)
  apply runsWith_post_mono (h := slice_payload_returns execute e caller base stop hreturnCode
    (bytesAt_frame hframe hreturnOwned hcReturn) hsReturn hstackE)
  intro t htResult
  have hretPointer : t.data.regs.rax = pointer := htResult.1.trans hptr
  refine ⟨ArrayReturn.of_result owned { caller with dmem := d.dmem } e.dmem e.zmms e.regs.rcx B t
    ?_ hframe htResult,?_,?_,?_,hretPointer,?_,?_,?_⟩
  · simpa only [hptr] using harray
  · simpa only [htResult.2.1,hretPointer] using hcountE
  · simpa only [htResult.2.1,hretPointer] using hwidthE
  · simpa only [htResult.2.1,hretPointer] using hcapacityE
  · simpa only [hretPointer] using halignedPointer
  · simpa only [hretPointer] using hnonnull
  · simpa only [htResult.2.1,hretPointer] using hclassE

end Mochi.Machine.Mmap
