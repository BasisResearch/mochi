import MochiMmap.SliceAllocHeaderCopy
import MochiMmap.SliceLocalSlots
import MochiMmap.SliceClamp
import MochiMmap.SlicePrefixEngine
import MochiMmap.SliceValue

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The complete private helper refines the original nonempty Lean slice
contained in the saved header, with a complete scalar-array header and frame. -/
theorem slice_vex_header_helper (owned resources : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (i n : Nat) (argI argN object payload : UInt64) (d : MachineData) (base entry stop : Int64) (size : UInt64)
    (a b c z : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcPrefix : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
    (hcCall : BytesAt d.dmem (base+53).toBitVec [0xe8,a,b,c,z])
    (ht : entry = base+58+rel32Offset a b c z)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec vexHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hcLoop : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hprefixOwned : ∀ j, j < sliceBodyPrefixBytes.length → owned (base.toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((base+53).toBitVec+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((base+90).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (d.regs.rdi.toBitVec+8#64+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < (m.slice i n).size → owned
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)+16#64))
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
    (hm : MapMemory d.dmem object d.regs.rdi payload size (fun j => m.model[j.toNat]?.getD 0))
    (hsizeLogical : size.toNat = m.model.size) (hbound : size.toNat < 2^63)
    (hi : NatArgument i argI) (hn : NatArgument n argN)
    (hargI : d.regs.rsi = offsetWord argI) (hargN : d.regs.rdx = offsetWord argN)
    (hheader : min i m.model.size+(m.slice i n).size ≤ 16) (hnonempty : 0 < (m.slice i n).size)
    (havailable : ∀ e : MachineData, e.dmem = (sliceSavedData d).dmem →
      e.regs.rsp = (sliceSavedData d).regs.rsp → e.regs.rdi.toNat = (m.slice i n).size+24 →
      available (nearCallData e (base+58)))
    (hcontract : AllocContract resources available entry runtime) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop
      (fun t => ArrayReturn owned d (m.slice i n) t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some (m.slice i n).size)
      (40+8*(m.slice i n).size) ⟨d,base⟩ := by
  have hBsize := slice_size m i n
  have hclamp := clampWords_toNat size argI argN i n hbound hi hn
  rw [hsizeLogical] at hclamp
  have hcode (e : MachineData) (pc : Nat) (hp : pc < 53)
      (hbytes : BytesAt e.dmem base.toBitVec sliceBodyPrefixBytes) :
      runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime ⟨e,base+.ofNat pc⟩ =
        stepWith fetchF ⟨e,base+.ofNat pc⟩ := by
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩ (hentryOutside pc (by omega))]
    exact slice_prefix_scalar e base pc hp hbytes
  apply runsWith_fuel_mono (n := ((23+8*(m.slice i n).size)+11)+6) (by omega)
  refine slice_save_loaded (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    owned d base stop ((23+8*(m.slice i n).size)+11) _ (fun e pc hp hbytes => hcode e pc (by omega) hbytes)
    hcPrefix hprefixOwned hsaveDisjoint (fun pc hp => hs pc (by omega))
    w8 w16 w24 w32 h8 h16 h24 h32 ?_
  intro e hregs hmem _ hframe
  have herdi : e.regs.rdi = d.regs.rdi := by rw [hregs]; rfl
  have hersi : e.regs.rsi = offsetWord argI := by rw [hregs]; exact hargI
  have herdx : e.regs.rdx = offsetWord argN := by rw [hregs]; exact hargN
  have hload : Mem.loadInt e.dmem (e.regs.rdi.toBitVec+8#64) 8 = some size.toNat := by
    rw [herdi,loadInt_frame _ _ hframe hsizeOwned]
    exact hm.sizeWord
  refine slice_clamp_loaded (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    e base stop size (23+8*(m.slice i n).size) _ (fun f pc _ hp hbytes => hcode f pc hp hbytes)
    (bytesAt_frame hframe hprefixOwned hcPrefix) (fun pc _ hp => hs pc (by omega)) hload hbound ?_
  intro f hfmem _ hfsp hf13 hf14 hf15 _ hf12 hflen hfall hcounter
  have hstartF : f.regs.r12.toNat = min i m.model.size := by
    rw [hf12,hersi,minWord_comm (offsetWord argI) size]
    exact hclamp.1
  have hlenF : f.regs.rbp.toNat = (m.slice i n).size := by
    rw [hflen,hersi,herdx,minWord_comm (offsetWord argI) size]
    exact hclamp.2.trans hBsize.symm
  have hallocSize : f.regs.rdi.toNat = (m.slice i n).size+24 := by
    rw [hfall,←hflen,UInt64.toNat_add,hlenF]
    simp only [show (24:UInt64).toNat=24 by rfl,Nat.mod_eq_of_lt (show (m.slice i n).size+24 < 2^64 by omega)]
  have hmemF : f.dmem = (sliceSavedData d).dmem := hfmem.trans hmem
  have hspF : f.regs.rsp = (sliceSavedData d).regs.rsp := by rw [hfsp,hregs]
  have h14F : f.regs.r14 = (sliceSavedData d).regs.r14 := by rw [hf14,hregs]
  have h15F : f.regs.r15 = (sliceSavedData d).regs.r15 := by rw [hf15,hregs]
  have hmapF : f.regs.r13 = d.regs.rdi := by rw [hf13,hregs]; rfl
  have hframeF : ∀ p, owned p → f.dmem.get? p = d.dmem.get? p := by simpa only [hfmem] using hframe
  have hreadF (j : Nat) (hj : j < (m.slice i n).size) : Mem.loadInt f.dmem
      (f.regs.r13.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)+16#64) 1 =
        some ((m.slice i n)[j]?.getD 0).toNat := by
    rw [hmapF]
    have hloadFrame := loadInt_frame (d.regs.rdi.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)+16#64) 1 hframeF
      (fun index hi0 => by
        have hz : index = 0 := by omega
        subst index
        simpa only [BitVec.add_zero] using hsourceOwned j hj)
    rw [hloadFrame]
    have hindex : (BitVec.ofNat 64 (min i m.model.size+j)).toNat = min i m.model.size+j := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have hr := hm.header (BitVec.ofNat 64 (min i m.model.size+j))
      (by rw [hindex,hsizeLogical]; omega) (by rw [hindex]; omega)
    simpa only [hindex,slice_byte m i n j hj] using hr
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
  apply runsWith_post_mono (h := slice_vex_alloc_header_copy resources available runtime f d base entry stop
    (min i m.model.size) (m.slice i n) a b c z w64 (bytesAt_frame hframeF hcallOwned hcCall) ht
    (bytesAt_frame hframeF hheaderOwned hcHeader) (bytesAt_frame hframeF hsetupOwned hcSetup)
    (bytesAt_frame hframeF hloopOwned hcLoop) (bytesAt_frame hframeF hreturnOwned hcReturn)
    (fun j hj => hsubset _ (hheaderOwned j hj)) (fun j hj => hsubset _ (hsetupOwned j hj))
    (fun j hj => hsubset _ (hloopOwned j hj)) (fun j hj => hsubset _ (hreturnOwned j hj))
    (by simpa only [hspF] using hstackOwned)
    (fun j hj => by rw [hmapF]; exact hsubset _ (hsourceOwned j hj))
    (by simpa only [hcallAddr] using hcallDisjoint) hs hentryOutside hsEntry hslot
    (havailable f hmemF hspF hallocSize) (by rw [hcallSP,stack_align_sub64]; exact halign) hcontract
    hheader hnonempty hstartF hlenF.symm hallocSize hcounter hreadF hstackF)
  intro result hr
  exact ⟨ArrayReturn.rebase (caller := d) (before := f.dmem) hr.1 hsubset hframeF,hr.2⟩

/-- The complete private helper refines the original nonempty Lean slice
contained in the saved header, with a complete scalar-array header and frame. -/
theorem slice_legacy_header_helper (owned resources : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (i n : Nat) (argI argN object payload : UInt64) (d : MachineData) (base entry stop : Int64) (size : UInt64)
    (a b c z : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcPrefix : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
    (hcCall : BytesAt d.dmem (base+53).toBitVec [0xe8,a,b,c,z])
    (ht : entry = base+58+rel32Offset a b c z)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec legacyHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hcLoop : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hprefixOwned : ∀ j, j < sliceBodyPrefixBytes.length → owned (base.toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((base+53).toBitVec+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((base+89).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (d.regs.rdi.toBitVec+8#64+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < (m.slice i n).size → owned
      (d.regs.rdi.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)+16#64))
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
    (hm : MapMemory d.dmem object d.regs.rdi payload size (fun j => m.model[j.toNat]?.getD 0))
    (hsizeLogical : size.toNat = m.model.size) (hbound : size.toNat < 2^63)
    (hi : NatArgument i argI) (hn : NatArgument n argN)
    (hargI : d.regs.rsi = offsetWord argI) (hargN : d.regs.rdx = offsetWord argN)
    (hheader : min i m.model.size+(m.slice i n).size ≤ 16) (hnonempty : 0 < (m.slice i n).size)
    (havailable : ∀ e : MachineData, e.dmem = (sliceSavedData d).dmem →
      e.regs.rsp = (sliceSavedData d).regs.rsp → e.regs.rdi.toNat = (m.slice i n).size+24 →
      available (nearCallData e (base+58)))
    (hcontract : AllocContract resources available entry runtime) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop
      (fun t => ArrayReturn owned d (m.slice i n) t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some (m.slice i n).size)
      (40+8*(m.slice i n).size) ⟨d,base⟩ := by
  have hBsize := slice_size m i n
  have hclamp := clampWords_toNat size argI argN i n hbound hi hn
  rw [hsizeLogical] at hclamp
  have hcode (e : MachineData) (pc : Nat) (hp : pc < 53)
      (hbytes : BytesAt e.dmem base.toBitVec sliceBodyPrefixBytes) :
      runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime ⟨e,base+.ofNat pc⟩ =
        stepWith fetchF ⟨e,base+.ofNat pc⟩ := by
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩ (hentryOutside pc (by omega))]
    exact slice_prefix_scalar e base pc hp hbytes
  apply runsWith_fuel_mono (n := ((23+8*(m.slice i n).size)+11)+6) (by omega)
  refine slice_save_loaded (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    owned d base stop ((23+8*(m.slice i n).size)+11) _ (fun e pc hp hbytes => hcode e pc (by omega) hbytes)
    hcPrefix hprefixOwned hsaveDisjoint (fun pc hp => hs pc (by omega))
    w8 w16 w24 w32 h8 h16 h24 h32 ?_
  intro e hregs hmem _ hframe
  have herdi : e.regs.rdi = d.regs.rdi := by rw [hregs]; rfl
  have hersi : e.regs.rsi = offsetWord argI := by rw [hregs]; exact hargI
  have herdx : e.regs.rdx = offsetWord argN := by rw [hregs]; exact hargN
  have hload : Mem.loadInt e.dmem (e.regs.rdi.toBitVec+8#64) 8 = some size.toNat := by
    rw [herdi,loadInt_frame _ _ hframe hsizeOwned]
    exact hm.sizeWord
  refine slice_clamp_loaded (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    e base stop size (23+8*(m.slice i n).size) _ (fun f pc _ hp hbytes => hcode f pc hp hbytes)
    (bytesAt_frame hframe hprefixOwned hcPrefix) (fun pc _ hp => hs pc (by omega)) hload hbound ?_
  intro f hfmem _ hfsp hf13 hf14 hf15 _ hf12 hflen hfall hcounter
  have hstartF : f.regs.r12.toNat = min i m.model.size := by
    rw [hf12,hersi,minWord_comm (offsetWord argI) size]
    exact hclamp.1
  have hlenF : f.regs.rbp.toNat = (m.slice i n).size := by
    rw [hflen,hersi,herdx,minWord_comm (offsetWord argI) size]
    exact hclamp.2.trans hBsize.symm
  have hallocSize : f.regs.rdi.toNat = (m.slice i n).size+24 := by
    rw [hfall,←hflen,UInt64.toNat_add,hlenF]
    simp only [show (24:UInt64).toNat=24 by rfl,Nat.mod_eq_of_lt (show (m.slice i n).size+24 < 2^64 by omega)]
  have hmemF : f.dmem = (sliceSavedData d).dmem := hfmem.trans hmem
  have hspF : f.regs.rsp = (sliceSavedData d).regs.rsp := by rw [hfsp,hregs]
  have h14F : f.regs.r14 = (sliceSavedData d).regs.r14 := by rw [hf14,hregs]
  have h15F : f.regs.r15 = (sliceSavedData d).regs.r15 := by rw [hf15,hregs]
  have hmapF : f.regs.r13 = d.regs.rdi := by rw [hf13,hregs]; rfl
  have hframeF : ∀ p, owned p → f.dmem.get? p = d.dmem.get? p := by simpa only [hfmem] using hframe
  have hreadF (j : Nat) (hj : j < (m.slice i n).size) : Mem.loadInt f.dmem
      (f.regs.r13.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)+16#64) 1 =
        some ((m.slice i n)[j]?.getD 0).toNat := by
    rw [hmapF]
    have hloadFrame := loadInt_frame (d.regs.rdi.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)+16#64) 1 hframeF
      (fun index hi0 => by
        have hz : index = 0 := by omega
        subst index
        simpa only [BitVec.add_zero] using hsourceOwned j hj)
    rw [hloadFrame]
    have hindex : (BitVec.ofNat 64 (min i m.model.size+j)).toNat = min i m.model.size+j := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have hr := hm.header (BitVec.ofNat 64 (min i m.model.size+j))
      (by rw [hindex,hsizeLogical]; omega) (by rw [hindex]; omega)
    simpa only [hindex,slice_byte m i n j hj] using hr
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
  apply runsWith_post_mono (h := slice_legacy_alloc_header_copy resources available runtime f d base entry stop
    (min i m.model.size) (m.slice i n) a b c z w64 (bytesAt_frame hframeF hcallOwned hcCall) ht
    (bytesAt_frame hframeF hheaderOwned hcHeader) (bytesAt_frame hframeF hsetupOwned hcSetup)
    (bytesAt_frame hframeF hloopOwned hcLoop) (bytesAt_frame hframeF hreturnOwned hcReturn)
    (fun j hj => hsubset _ (hheaderOwned j hj)) (fun j hj => hsubset _ (hsetupOwned j hj))
    (fun j hj => hsubset _ (hloopOwned j hj)) (fun j hj => hsubset _ (hreturnOwned j hj))
    (by simpa only [hspF] using hstackOwned)
    (fun j hj => by rw [hmapF]; exact hsubset _ (hsourceOwned j hj))
    (by simpa only [hcallAddr] using hcallDisjoint) hs hentryOutside hsEntry hslot
    (havailable f hmemF hspF hallocSize) (by rw [hcallSP,stack_align_sub64]; exact halign) hcontract
    hheader hnonempty hstartF hlenF.symm hallocSize hcounter hreadF hstackF)
  intro result hr
  exact ⟨ArrayReturn.rebase (caller := d) (before := f.dmem) hr.1 hsubset hframeF,hr.2⟩

end Mochi.Machine.Mmap
