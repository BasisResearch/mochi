import MochiMmap.SliceAllocZero
import MochiMmap.SliceLocalSlots
import MochiMmap.SliceClamp
import MochiMmap.SliceZeroCorrect
import MochiMmap.SlicePrefixEngine

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The complete private helper returns the existing zero-length Lean slice,
including the actual saves, clamp, allocation CALL, header, branch and return. -/
theorem slice_vex_zero_helper (owned resources : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (i : Nat) (d : MachineData) (base entry stop : Int64) (size : UInt64)
    (a b c z : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcPrefix : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
    (hcCall : BytesAt d.dmem (base+53).toBitVec [0xe8,a,b,c,z])
    (ht : entry = base+58+rel32Offset a b c z)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec vexHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hprefixOwned : ∀ j, j < sliceBodyPrefixBytes.length → owned (base.toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((base+53).toBitVec+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((base+90).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (d.regs.rdi.toBitVec+8#64+BitVec.ofNat 64 j))
    (hsubset : ∀ p, owned p → resources p)
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      resources ((sliceSavedData d).regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsaveDisjoint : ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (hcallDisjoint : ∀ p, resources p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-64#64+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hentryOutside : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ entry) (hsEntry : entry ≠ stop)
    (h8 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-32#64) 8 = some w32)
    (h64 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-64#64) 8 = some w64)
    (hreturnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some returnWord)
    (hreturnValue : BitVec.ofInt 64 returnWord = stop.toBitVec)
    (halign : d.regs.rsp.toNat % 16 = 8)
    (hsize : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8 = some size.toNat)
    (hbound : size.toNat < 2^63) (hzeroArg : d.regs.rdx = 0)
    (havailable : ∀ e : MachineData, e.dmem = (sliceSavedData d).dmem →
      e.regs.rsp = (sliceSavedData d).regs.rsp → e.regs.rdi.toNat = 24 →
      available (nearCallData e (base+58)))
    (hcontract : AllocContract resources available entry runtime) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop
      (ArrayReturn owned d (m.slice i 0)) 35 ⟨d,base⟩ := by
  have hcode (e : MachineData) (pc : Nat) (hp : pc < 53)
      (hbytes : BytesAt e.dmem base.toBitVec sliceBodyPrefixBytes) :
      runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime ⟨e,base+.ofNat pc⟩ =
        stepWith fetchF ⟨e,base+.ofNat pc⟩ := by
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩ (hentryOutside pc (by omega))]
    exact slice_prefix_scalar e base pc hp hbytes
  refine slice_save_loaded (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    owned d base stop 29 _ (fun e pc hp hbytes => hcode e pc (by omega) hbytes)
    hcPrefix hprefixOwned hsaveDisjoint (fun pc hp => hs pc (by omega))
    w8 w16 w24 w32 h8 h16 h24 h32 ?_
  intro e hregs hmem _ hframe
  have herdi : e.regs.rdi = d.regs.rdi := by rw [hregs]; rfl
  have herdx : e.regs.rdx = 0 := by rw [hregs]; exact hzeroArg
  have hload : Mem.loadInt e.dmem (e.regs.rdi.toBitVec+8#64) 8 = some size.toNat := by
    rw [herdi,loadInt_frame _ _ hframe hsizeOwned]
    exact hsize
  refine slice_clamp_loaded (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    e base stop size 18 _ (fun f pc _ hp hbytes => hcode f pc hp hbytes)
    (bytesAt_frame hframe hprefixOwned hcPrefix) (fun pc _ hp => hs pc (by omega)) hload hbound ?_
  intro f hfmem _ hfsp _ hf14 hf15 _ _ hflen hfall _
  have hbp : f.regs.rbp = 0 := by
    apply UInt64.toNat_inj.mp
    simp only [hflen,herdx,minWord_toNat,Nat.min_zero,show (0:UInt64).toNat=0 by rfl]
  have hallocSize : f.regs.rdi.toNat = 24 := by rw [hfall,←hflen,hbp]; rfl
  have hmemF : f.dmem = (sliceSavedData d).dmem := hfmem.trans hmem
  have hspF : f.regs.rsp = (sliceSavedData d).regs.rsp := by rw [hfsp,hregs]
  have h14F : f.regs.r14 = (sliceSavedData d).regs.r14 := by rw [hf14,hregs]
  have h15F : f.regs.r15 = (sliceSavedData d).regs.r15 := by rw [hf15,hregs]
  have hframeF : ∀ p, owned p → f.dmem.get? p = d.dmem.get? p := by simpa only [hfmem] using hframe
  have hcallSP : (nearCallData f (base+58)).regs.rsp = d.regs.rsp-64 := by
    change f.regs.rsp-8 = d.regs.rsp-64
    rw [hspF]
    exact slice_saved_call_rsp d (base+58)
  have hcallAddr : f.regs.rsp.toBitVec-8#64 = d.regs.rsp.toBitVec-64#64 := by
    have h := congrArg UInt64.toBitVec hcallSP
    simpa only [nearCallData,eqCallData,UInt64.toBitVec_sub,UInt64.toBitVec_ofNat] using h
  have hslot : Mem.loadInt f.dmem (f.regs.rsp.toBitVec-8#64) 8 = some w64 := by
    rw [hcallAddr,hmemF,slice_saved_call_slot]
    exact h64
  have hstack := SliceReturnStack.saved d stop returnWord hreturnWord hreturnValue
  have hstackF := hstack.frame resources (sliceSavedData d) f d stop hspF h14F h15F
    (fun p _ => congrArg (fun mem : DataMem => mem.get? p) hmemF) hstackOwned
  apply runsWith_post_mono (h := slice_vex_alloc_zero resources available runtime m i 0
    f d base entry stop a b c z w64 (bytesAt_frame hframeF hcallOwned hcCall) ht
    (bytesAt_frame hframeF hheaderOwned hcHeader) (bytesAt_frame hframeF hsetupOwned hcSetup)
    (bytesAt_frame hframeF hreturnOwned hcReturn)
    (fun j hj => hsubset _ (hheaderOwned j hj)) (fun j hj => hsubset _ (hsetupOwned j hj))
    (fun j hj => hsubset _ (hreturnOwned j hj)) (by simpa only [hspF] using hstackOwned)
    (by simpa only [hcallAddr] using hcallDisjoint) hs hentryOutside hsEntry hslot
    (havailable f hmemF hspF hallocSize) (by rw [hcallSP,stack_align_sub64]; exact halign)
    hcontract (by rw [hbp]; rfl) hallocSize (slice_zero_body m i) hstackF)
  intro result hr
  exact ArrayReturn.rebase (caller := d) (before := f.dmem) hr hsubset hframeF

/-- The complete private helper returns the existing zero-length Lean slice,
including the actual saves, clamp, allocation CALL, header, branch and return. -/
theorem slice_legacy_zero_helper (owned resources : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (i : Nat) (d : MachineData) (base entry stop : Int64) (size : UInt64)
    (a b c z : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcPrefix : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
    (hcCall : BytesAt d.dmem (base+53).toBitVec [0xe8,a,b,c,z])
    (ht : entry = base+58+rel32Offset a b c z)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec legacyHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hprefixOwned : ∀ j, j < sliceBodyPrefixBytes.length → owned (base.toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((base+53).toBitVec+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((base+89).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (d.regs.rdi.toBitVec+8#64+BitVec.ofNat 64 j))
    (hsubset : ∀ p, owned p → resources p)
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      resources ((sliceSavedData d).regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsaveDisjoint : ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (hcallDisjoint : ∀ p, resources p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-64#64+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hentryOutside : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ entry) (hsEntry : entry ≠ stop)
    (h8 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-32#64) 8 = some w32)
    (h64 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-64#64) 8 = some w64)
    (hreturnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some returnWord)
    (hreturnValue : BitVec.ofInt 64 returnWord = stop.toBitVec)
    (halign : d.regs.rsp.toNat % 16 = 8)
    (hsize : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8 = some size.toNat)
    (hbound : size.toNat < 2^63) (hzeroArg : d.regs.rdx = 0)
    (havailable : ∀ e : MachineData, e.dmem = (sliceSavedData d).dmem →
      e.regs.rsp = (sliceSavedData d).regs.rsp → e.regs.rdi.toNat = 24 →
      available (nearCallData e (base+58)))
    (hcontract : AllocContract resources available entry runtime) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop
      (ArrayReturn owned d (m.slice i 0)) 35 ⟨d,base⟩ := by
  have hcode (e : MachineData) (pc : Nat) (hp : pc < 53)
      (hbytes : BytesAt e.dmem base.toBitVec sliceBodyPrefixBytes) :
      runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime ⟨e,base+.ofNat pc⟩ =
        stepWith fetchF ⟨e,base+.ofNat pc⟩ := by
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩ (hentryOutside pc (by omega))]
    exact slice_prefix_scalar e base pc hp hbytes
  refine slice_save_loaded (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    owned d base stop 29 _ (fun e pc hp hbytes => hcode e pc (by omega) hbytes)
    hcPrefix hprefixOwned hsaveDisjoint (fun pc hp => hs pc (by omega))
    w8 w16 w24 w32 h8 h16 h24 h32 ?_
  intro e hregs hmem _ hframe
  have herdi : e.regs.rdi = d.regs.rdi := by rw [hregs]; rfl
  have herdx : e.regs.rdx = 0 := by rw [hregs]; exact hzeroArg
  have hload : Mem.loadInt e.dmem (e.regs.rdi.toBitVec+8#64) 8 = some size.toNat := by
    rw [herdi,loadInt_frame _ _ hframe hsizeOwned]
    exact hsize
  refine slice_clamp_loaded (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    e base stop size 18 _ (fun f pc _ hp hbytes => hcode f pc hp hbytes)
    (bytesAt_frame hframe hprefixOwned hcPrefix) (fun pc _ hp => hs pc (by omega)) hload hbound ?_
  intro f hfmem _ hfsp _ hf14 hf15 _ _ hflen hfall _
  have hbp : f.regs.rbp = 0 := by
    apply UInt64.toNat_inj.mp
    simp only [hflen,herdx,minWord_toNat,Nat.min_zero,show (0:UInt64).toNat=0 by rfl]
  have hallocSize : f.regs.rdi.toNat = 24 := by rw [hfall,←hflen,hbp]; rfl
  have hmemF : f.dmem = (sliceSavedData d).dmem := hfmem.trans hmem
  have hspF : f.regs.rsp = (sliceSavedData d).regs.rsp := by rw [hfsp,hregs]
  have h14F : f.regs.r14 = (sliceSavedData d).regs.r14 := by rw [hf14,hregs]
  have h15F : f.regs.r15 = (sliceSavedData d).regs.r15 := by rw [hf15,hregs]
  have hframeF : ∀ p, owned p → f.dmem.get? p = d.dmem.get? p := by simpa only [hfmem] using hframe
  have hcallSP : (nearCallData f (base+58)).regs.rsp = d.regs.rsp-64 := by
    change f.regs.rsp-8 = d.regs.rsp-64
    rw [hspF]
    exact slice_saved_call_rsp d (base+58)
  have hcallAddr : f.regs.rsp.toBitVec-8#64 = d.regs.rsp.toBitVec-64#64 := by
    have h := congrArg UInt64.toBitVec hcallSP
    simpa only [nearCallData,eqCallData,UInt64.toBitVec_sub,UInt64.toBitVec_ofNat] using h
  have hslot : Mem.loadInt f.dmem (f.regs.rsp.toBitVec-8#64) 8 = some w64 := by
    rw [hcallAddr,hmemF,slice_saved_call_slot]
    exact h64
  have hstack := SliceReturnStack.saved d stop returnWord hreturnWord hreturnValue
  have hstackF := hstack.frame resources (sliceSavedData d) f d stop hspF h14F h15F
    (fun p _ => congrArg (fun mem : DataMem => mem.get? p) hmemF) hstackOwned
  apply runsWith_post_mono (h := slice_legacy_alloc_zero resources available runtime m i 0
    f d base entry stop a b c z w64 (bytesAt_frame hframeF hcallOwned hcCall) ht
    (bytesAt_frame hframeF hheaderOwned hcHeader) (bytesAt_frame hframeF hsetupOwned hcSetup)
    (bytesAt_frame hframeF hreturnOwned hcReturn)
    (fun j hj => hsubset _ (hheaderOwned j hj)) (fun j hj => hsubset _ (hsetupOwned j hj))
    (fun j hj => hsubset _ (hreturnOwned j hj)) (by simpa only [hspF] using hstackOwned)
    (by simpa only [hcallAddr] using hcallDisjoint) hs hentryOutside hsEntry hslot
    (havailable f hmemF hspF hallocSize) (by rw [hcallSP,stack_align_sub64]; exact halign)
    hcontract (by rw [hbp]; rfl) hallocSize (slice_zero_body m i) hstackF)
  intro result hr
  exact ArrayReturn.rebase (caller := d) (before := f.dmem) hr hsubset hframeF

end Mochi.Machine.Mmap
