import MochiMmap.SliceAllocAll
import MochiMmap.SliceSource
import MochiMmap.SliceLocalSlots
import MochiMmap.SliceClamp
import MochiMmap.SlicePrefixEngine

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Every natural offset and length refines the original Lean slice through
all saves/clamps, allocation, header construction, copy paths and return. -/
theorem slice_vex_helper_all (execute : MachineState → Effects)
    (owned resources : BitVec 64 → Prop) (available allocAvailable : MachineData → Prop) (runtime allocator : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (i n : Nat) (argI argN object : UInt64) (d : MachineData) (base entry allocEntry stop : Int64) (payload size : UInt64) (a b c z aa ab ac az : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcode : ∀ (e : MachineData) (pc : Nat), pc < 53 →
      BytesAt e.dmem base.toBitVec sliceBodyPrefixBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hallocCode : ∀ e : MachineData, BytesAt e.dmem (base+53).toBitVec [0xe8,aa,ab,ac,az] →
      execute ⟨e,base+53⟩ = stepWith fetchF ⟨e,base+53⟩)
    (hruntimeAlloc : ∀ e : MachineData, execute ⟨e,allocEntry⟩ = allocator ⟨e,allocEntry⟩)
    (hcPrefix : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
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
    (hprefixOwned : ∀ j, j < sliceBodyPrefixBytes.length → owned (base.toBitVec+BitVec.ofNat 64 j))
    (hallocOwned : ∀ j, j < 5 → owned ((base+53).toBitVec+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (d.regs.rdi.toBitVec+8#64+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((base+90).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hshortOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hprepareOwned : ∀ j, j < slicePayloadPrefixBytes.length → owned ((base+176).toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((base+201).toBitVec+BitVec.ofNat 64 j))
    (hreloadOwned : ∀ j, j < slicePayloadReloadBytes.length → owned ((base+206).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < slicePayloadReturnBytes.length → owned ((base+211).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      resources ((sliceSavedData d).regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < min (m.slice i n).size (16-(min i m.model.size)) →
      owned (d.regs.rdi.toBitVec+BitVec.ofNat 64 ((min i m.model.size)+j)+16#64))
    (hmapOwned : ∀ j, j < 8 → owned (d.regs.rdi.toBitVec+BitVec.ofNat 64 j))
    (hpayloadOwned : ∀ j, j < (m.slice i n).size-min (m.slice i n).size (16-(min i m.model.size)) →
      owned (payload.toBitVec+BitVec.ofNat 64 ((min i m.model.size)+min (m.slice i n).size (16-(min i m.model.size)))+BitVec.ofNat 64 j))
    (hsubset : ∀ p, owned p → resources p)
    (hsaveDisjoint : ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (hcallDisjoint : ∀ p, resources p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-64#64+BitVec.ofNat 64 j)
    (hspillDisjoint : ∀ p, resources p → ∀ j, j < 8 →
      p ≠ (sliceSavedData d).regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
    (h8 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-32#64) 8 = some w32)
    (h64 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-64#64) 8 = some w64)
    (hreturnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some returnWord)
    (hreturnValue : BitVec.ofInt 64 returnWord = stop.toBitVec)
    (halign : d.regs.rsp.toNat % 16 = 8)
    (hallocAvailable : ∀ e : MachineData, e.dmem = (sliceSavedData d).dmem →
      e.regs.rsp = (sliceSavedData d).regs.rsp → e.regs.rdi.toNat = (m.slice i n).size+24 →
      allocAvailable (nearCallData e (base+58)))
    (hallocContract : AllocAbiContract resources allocAvailable allocEntry allocator)
    (havailable : ∀ (e : MachineData) (pointer : UInt64), e.regs.rsp = d.regs.rsp-64 →
      e.regs.rsi.toBitVec = payload.toBitVec+BitVec.ofNat 64 ((min i m.model.size)+min (m.slice i n).size (16-(min i m.model.size))) →
      e.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 (min (m.slice i n).size (16-(min i m.model.size)))+24#64 →
      e.regs.rdx.toNat = (m.slice i n).size-min (m.slice i n).size (16-(min i m.model.size)) → available e)
    (hm : MapMemory d.dmem object d.regs.rdi payload size (fun j => m.model[j.toNat]?.getD 0))
    (hsizeLogical : size.toNat = m.model.size) (hbound : size.toNat < 2^63)
    (hi : NatArgument i argI) (hn : NatArgument n argN)
    (hargI : d.regs.rsi = offsetWord argI) (hargN : d.regs.rdx = offsetWord argN)
    (hcontract : ∀ pointer : UInt64, MemcpyContract
      (fun p => ((resources p ∨ ∃ j, j < 24 ∧ p = pointer.toBitVec+BitVec.ofNat 64 j) ∨
        ∃ j, j < min (m.slice i n).size (16-(min i m.model.size)) ∧
        p = pointer.toBitVec+BitVec.ofNat 64 j+24#64) ∨
        ∃ j, j < 8 ∧ p = (sliceSavedData d).regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
      available entry runtime)
    :
    runsWith execute stop
      (fun t => ArrayReturn owned d (m.slice i n) t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some (m.slice i n).size ∧
        t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0)
      (53+8*min (m.slice i n).size (16-(min i m.model.size))) ⟨d,base⟩ := by
  have hmodelBound : m.model.size < 2^63 := by rw [←hsizeLogical]; exact hbound
  have hBsize := slice_size m i n
  have hclamp := clampWords_toNat size argI argN i n hbound hi hn
  rw [hsizeLogical] at hclamp
  apply runsWith_fuel_mono (n := ((36+8*min (m.slice i n).size (16-min i m.model.size))+11)+6) (by omega)
  refine slice_save_loaded execute
    owned d base stop ((36+8*min (m.slice i n).size (16-min i m.model.size))+11) _ (fun e pc hp hbytes => hcode e pc (by omega) hbytes)
    hcPrefix hprefixOwned hsaveDisjoint (fun pc hp => hs pc (by omega))
    w8 w16 w24 w32 h8 h16 h24 h32 ?_
  intro e hregs hmem _ hframe
  have herdi : e.regs.rdi = d.regs.rdi := by rw [hregs]; rfl
  have hersi : e.regs.rsi = offsetWord argI := by rw [hregs]; exact hargI
  have herdx : e.regs.rdx = offsetWord argN := by rw [hregs]; exact hargN
  have hload : Mem.loadInt e.dmem (e.regs.rdi.toBitVec+8#64) 8 = some size.toNat := by
    rw [herdi,loadInt_frame _ _ hframe hsizeOwned]
    exact hm.sizeWord
  refine slice_clamp_loaded execute
    e base stop size (36+8*min (m.slice i n).size (16-min i m.model.size)) _ (fun f pc _ hp hbytes => hcode f pc hp hbytes)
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
  have hreadF (j : Nat) (hj : j < min (m.slice i n).size (16-min i m.model.size)) :
      Mem.loadInt f.dmem
        (f.regs.r13.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)+16#64) 1 =
          some ((m.slice i n)[j]?.getD 0).toNat := by
    rw [hmapF]
    apply Eq.trans _ (slice_header_source m i n d.dmem object d.regs.rdi payload size
      hm hsizeLogical hmodelBound j hj)
    apply loadInt_frame _ 1 hframeF
    intro index hi0
    have hz : index = 0 := by omega
    subst index
    simpa only [BitVec.add_zero] using hsourceOwned j hj
  have hreadPayloadF (j : Nat)
      (hj : j < (m.slice i n).size-min (m.slice i n).size (16-min i m.model.size)) :
      Mem.loadInt f.dmem
        (payload.toBitVec+BitVec.ofNat 64 (min i m.model.size+
          min (m.slice i n).size (16-min i m.model.size))+BitVec.ofNat 64 j) 1 =
        some ((m.slice i n)[min (m.slice i n).size (16-min i m.model.size)+j]?.getD 0).toNat := by
    apply Eq.trans _ (slice_payload_source m i n d.dmem object d.regs.rdi payload size
      hm hsizeLogical hmodelBound j hj)
    apply loadInt_frame _ 1 hframeF
    intro index hi0
    have hz : index = 0 := by omega
    subst index
    simpa only [BitVec.add_zero] using hpayloadOwned j hj
  have hcallSP : (nearCallData f (base+58)).regs.rsp = d.regs.rsp-64 := by
    change f.regs.rsp-8 = d.regs.rsp-64
    rw [hspF]
    exact slice_saved_call_rsp d (base+58)
  change f.regs.rsp-8 = d.regs.rsp-64 at hcallSP
  have hcallAddr : f.regs.rsp.toBitVec-8#64 = d.regs.rsp.toBitVec-64#64 := by
    have h := congrArg UInt64.toBitVec hcallSP
    simpa only [nearCallData,eqCallData,UInt64.toBitVec_sub,UInt64.toBitVec_ofNat] using h
  have hslot : Mem.loadInt f.dmem (f.regs.rsp.toBitVec-8#64) 8 = some w64 := by
    rw [hcallAddr,hmemF,slice_saved_call_slot]
    exact h64
  have hstack := SliceReturnStack.saved d stop returnWord hreturnWord hreturnValue
  have hstackF := hstack.frame resources (sliceSavedData d) f d stop hspF h14F h15F
    (fun p _ => congrArg (fun mem : DataMem => mem.get? p) hmemF) hstackOwned
  have hcAllocF : BytesAt f.dmem (base+53).toBitVec [0xe8,aa,ab,ac,az] :=
    bytesAt_frame hframeF (by simpa using hallocOwned) hcAlloc
  apply runsWith_post_mono (h := slice_vex_alloc_all execute resources available allocAvailable
    runtime allocator f d base entry allocEntry stop payload (m.slice i n) (min i m.model.size)
    a b c z aa ab ac az w64 (hallocCode f hcAllocF) (hruntimeAlloc _) hcAllocF htAlloc
    hheaderCode hsetupCode hloopCode hshortCode hprepareCode hcallCode hruntime hreloadCode hreturnCode
    (bytesAt_frame hframeF hheaderOwned hcHeader) (bytesAt_frame hframeF hsetupOwned hcSetup)
    (bytesAt_frame hframeF hloopOwned hcLoop) (bytesAt_frame hframeF hshortOwned hcShort)
    (bytesAt_frame hframeF hprepareOwned hcPrepare) (bytesAt_frame hframeF (by simpa using hcallOwned) hcCall)
    (bytesAt_frame hframeF hreloadOwned hcReload) (bytesAt_frame hframeF hreturnOwned hcReturn)
    ht hs hsEntry hsAlloc (fun j hj => hsubset _ (hheaderOwned j hj))
    (fun j hj => hsubset _ (hsetupOwned j hj)) (fun j hj => hsubset _ (hloopOwned j hj))
    (fun j hj => hsubset _ (hshortOwned j hj)) (fun j hj => hsubset _ (hprepareOwned j hj))
    (fun j hj => hsubset _ (hcallOwned j hj)) (fun j hj => hsubset _ (hreloadOwned j hj))
    (fun j hj => hsubset _ (hreturnOwned j hj))
    (by simpa only [hspF] using hstackOwned)
    (by simpa only [hmapF] using fun j hj => hsubset _ (hsourceOwned j hj))
    (by simpa only [hmapF] using fun j hj => hsubset _ (hmapOwned j hj))
    (fun j hj => hsubset _ (hpayloadOwned j hj))
    (by simpa only [hcallAddr] using hcallDisjoint) (by simpa only [hspF] using hspillDisjoint)
    hslot (by change (f.regs.rsp-8).toNat % 16 = 8; rw [hcallSP,stack_align_sub64]; exact halign)
    (hallocAvailable f hmemF hspF hallocSize) hallocContract
    (by
      intro g pointer hspG hsrc hdest hbytes
      exact havailable g pointer (hspG.trans hcallSP) hsrc hdest hbytes)
    (by omega) hstartF hlenF hallocSize hcounter
    (by rw [hmapF,loadInt_frame _ 8 hframeF hmapOwned]; exact hm.payloadPointer)
    hreadF hreadPayloadF (by simpa only [hspF] using hcontract) hstackF)
  intro result hr
  exact ⟨ArrayReturn.rebase (caller := d) (before := f.dmem) hr.1 hsubset hframeF,hr.2⟩

/-- Every natural offset and length refines the original Lean slice through
all saves/clamps, allocation, header construction, copy paths and return. -/
theorem slice_legacy_helper_all (execute : MachineState → Effects)
    (owned resources : BitVec 64 → Prop) (available allocAvailable : MachineData → Prop) (runtime allocator : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (i n : Nat) (argI argN object : UInt64) (d : MachineData) (base entry allocEntry stop : Int64) (payload size : UInt64) (a b c z aa ab ac az : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcode : ∀ (e : MachineData) (pc : Nat), pc < 53 →
      BytesAt e.dmem base.toBitVec sliceBodyPrefixBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hallocCode : ∀ e : MachineData, BytesAt e.dmem (base+53).toBitVec [0xe8,aa,ab,ac,az] →
      execute ⟨e,base+53⟩ = stepWith fetchF ⟨e,base+53⟩)
    (hruntimeAlloc : ∀ e : MachineData, execute ⟨e,allocEntry⟩ = allocator ⟨e,allocEntry⟩)
    (hcPrefix : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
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
    (hprefixOwned : ∀ j, j < sliceBodyPrefixBytes.length → owned (base.toBitVec+BitVec.ofNat 64 j))
    (hallocOwned : ∀ j, j < 5 → owned ((base+53).toBitVec+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (d.regs.rdi.toBitVec+8#64+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((base+89).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hshortOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hprepareOwned : ∀ j, j < slicePayloadPrefixBytes.length → owned ((base+176).toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((base+201).toBitVec+BitVec.ofNat 64 j))
    (hreloadOwned : ∀ j, j < slicePayloadReloadBytes.length → owned ((base+206).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < slicePayloadReturnBytes.length → owned ((base+211).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      resources ((sliceSavedData d).regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < min (m.slice i n).size (16-(min i m.model.size)) →
      owned (d.regs.rdi.toBitVec+BitVec.ofNat 64 ((min i m.model.size)+j)+16#64))
    (hmapOwned : ∀ j, j < 8 → owned (d.regs.rdi.toBitVec+BitVec.ofNat 64 j))
    (hpayloadOwned : ∀ j, j < (m.slice i n).size-min (m.slice i n).size (16-(min i m.model.size)) →
      owned (payload.toBitVec+BitVec.ofNat 64 ((min i m.model.size)+min (m.slice i n).size (16-(min i m.model.size)))+BitVec.ofNat 64 j))
    (hsubset : ∀ p, owned p → resources p)
    (hsaveDisjoint : ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (hcallDisjoint : ∀ p, resources p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-64#64+BitVec.ofNat 64 j)
    (hspillDisjoint : ∀ p, resources p → ∀ j, j < 8 →
      p ≠ (sliceSavedData d).regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
    (h8 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-32#64) 8 = some w32)
    (h64 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-64#64) 8 = some w64)
    (hreturnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some returnWord)
    (hreturnValue : BitVec.ofInt 64 returnWord = stop.toBitVec)
    (halign : d.regs.rsp.toNat % 16 = 8)
    (hallocAvailable : ∀ e : MachineData, e.dmem = (sliceSavedData d).dmem →
      e.regs.rsp = (sliceSavedData d).regs.rsp → e.regs.rdi.toNat = (m.slice i n).size+24 →
      allocAvailable (nearCallData e (base+58)))
    (hallocContract : AllocAbiContract resources allocAvailable allocEntry allocator)
    (havailable : ∀ (e : MachineData) (pointer : UInt64), e.regs.rsp = d.regs.rsp-64 →
      e.regs.rsi.toBitVec = payload.toBitVec+BitVec.ofNat 64 ((min i m.model.size)+min (m.slice i n).size (16-(min i m.model.size))) →
      e.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 (min (m.slice i n).size (16-(min i m.model.size)))+24#64 →
      e.regs.rdx.toNat = (m.slice i n).size-min (m.slice i n).size (16-(min i m.model.size)) → available e)
    (hm : MapMemory d.dmem object d.regs.rdi payload size (fun j => m.model[j.toNat]?.getD 0))
    (hsizeLogical : size.toNat = m.model.size) (hbound : size.toNat < 2^63)
    (hi : NatArgument i argI) (hn : NatArgument n argN)
    (hargI : d.regs.rsi = offsetWord argI) (hargN : d.regs.rdx = offsetWord argN)
    (hcontract : ∀ pointer : UInt64, MemcpyContract
      (fun p => ((resources p ∨ ∃ j, j < 24 ∧ p = pointer.toBitVec+BitVec.ofNat 64 j) ∨
        ∃ j, j < min (m.slice i n).size (16-(min i m.model.size)) ∧
        p = pointer.toBitVec+BitVec.ofNat 64 j+24#64) ∨
        ∃ j, j < 8 ∧ p = (sliceSavedData d).regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
      available entry runtime)
    :
    runsWith execute stop
      (fun t => ArrayReturn owned d (m.slice i n) t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some (m.slice i n).size ∧
        t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0)
      (53+8*min (m.slice i n).size (16-(min i m.model.size))) ⟨d,base⟩ := by
  have hmodelBound : m.model.size < 2^63 := by rw [←hsizeLogical]; exact hbound
  have hBsize := slice_size m i n
  have hclamp := clampWords_toNat size argI argN i n hbound hi hn
  rw [hsizeLogical] at hclamp
  apply runsWith_fuel_mono (n := ((36+8*min (m.slice i n).size (16-min i m.model.size))+11)+6) (by omega)
  refine slice_save_loaded execute
    owned d base stop ((36+8*min (m.slice i n).size (16-min i m.model.size))+11) _ (fun e pc hp hbytes => hcode e pc (by omega) hbytes)
    hcPrefix hprefixOwned hsaveDisjoint (fun pc hp => hs pc (by omega))
    w8 w16 w24 w32 h8 h16 h24 h32 ?_
  intro e hregs hmem _ hframe
  have herdi : e.regs.rdi = d.regs.rdi := by rw [hregs]; rfl
  have hersi : e.regs.rsi = offsetWord argI := by rw [hregs]; exact hargI
  have herdx : e.regs.rdx = offsetWord argN := by rw [hregs]; exact hargN
  have hload : Mem.loadInt e.dmem (e.regs.rdi.toBitVec+8#64) 8 = some size.toNat := by
    rw [herdi,loadInt_frame _ _ hframe hsizeOwned]
    exact hm.sizeWord
  refine slice_clamp_loaded execute
    e base stop size (36+8*min (m.slice i n).size (16-min i m.model.size)) _ (fun f pc _ hp hbytes => hcode f pc hp hbytes)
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
  have hreadF (j : Nat) (hj : j < min (m.slice i n).size (16-min i m.model.size)) :
      Mem.loadInt f.dmem
        (f.regs.r13.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)+16#64) 1 =
          some ((m.slice i n)[j]?.getD 0).toNat := by
    rw [hmapF]
    apply Eq.trans _ (slice_header_source m i n d.dmem object d.regs.rdi payload size
      hm hsizeLogical hmodelBound j hj)
    apply loadInt_frame _ 1 hframeF
    intro index hi0
    have hz : index = 0 := by omega
    subst index
    simpa only [BitVec.add_zero] using hsourceOwned j hj
  have hreadPayloadF (j : Nat)
      (hj : j < (m.slice i n).size-min (m.slice i n).size (16-min i m.model.size)) :
      Mem.loadInt f.dmem
        (payload.toBitVec+BitVec.ofNat 64 (min i m.model.size+
          min (m.slice i n).size (16-min i m.model.size))+BitVec.ofNat 64 j) 1 =
        some ((m.slice i n)[min (m.slice i n).size (16-min i m.model.size)+j]?.getD 0).toNat := by
    apply Eq.trans _ (slice_payload_source m i n d.dmem object d.regs.rdi payload size
      hm hsizeLogical hmodelBound j hj)
    apply loadInt_frame _ 1 hframeF
    intro index hi0
    have hz : index = 0 := by omega
    subst index
    simpa only [BitVec.add_zero] using hpayloadOwned j hj
  have hcallSP : (nearCallData f (base+58)).regs.rsp = d.regs.rsp-64 := by
    change f.regs.rsp-8 = d.regs.rsp-64
    rw [hspF]
    exact slice_saved_call_rsp d (base+58)
  change f.regs.rsp-8 = d.regs.rsp-64 at hcallSP
  have hcallAddr : f.regs.rsp.toBitVec-8#64 = d.regs.rsp.toBitVec-64#64 := by
    have h := congrArg UInt64.toBitVec hcallSP
    simpa only [nearCallData,eqCallData,UInt64.toBitVec_sub,UInt64.toBitVec_ofNat] using h
  have hslot : Mem.loadInt f.dmem (f.regs.rsp.toBitVec-8#64) 8 = some w64 := by
    rw [hcallAddr,hmemF,slice_saved_call_slot]
    exact h64
  have hstack := SliceReturnStack.saved d stop returnWord hreturnWord hreturnValue
  have hstackF := hstack.frame resources (sliceSavedData d) f d stop hspF h14F h15F
    (fun p _ => congrArg (fun mem : DataMem => mem.get? p) hmemF) hstackOwned
  have hcAllocF : BytesAt f.dmem (base+53).toBitVec [0xe8,aa,ab,ac,az] :=
    bytesAt_frame hframeF (by simpa using hallocOwned) hcAlloc
  apply runsWith_post_mono (h := slice_legacy_alloc_all execute resources available allocAvailable
    runtime allocator f d base entry allocEntry stop payload (m.slice i n) (min i m.model.size)
    a b c z aa ab ac az w64 (hallocCode f hcAllocF) (hruntimeAlloc _) hcAllocF htAlloc
    hheaderCode hsetupCode hloopCode hshortCode hprepareCode hcallCode hruntime hreloadCode hreturnCode
    (bytesAt_frame hframeF hheaderOwned hcHeader) (bytesAt_frame hframeF hsetupOwned hcSetup)
    (bytesAt_frame hframeF hloopOwned hcLoop) (bytesAt_frame hframeF hshortOwned hcShort)
    (bytesAt_frame hframeF hprepareOwned hcPrepare) (bytesAt_frame hframeF (by simpa using hcallOwned) hcCall)
    (bytesAt_frame hframeF hreloadOwned hcReload) (bytesAt_frame hframeF hreturnOwned hcReturn)
    ht hs hsEntry hsAlloc (fun j hj => hsubset _ (hheaderOwned j hj))
    (fun j hj => hsubset _ (hsetupOwned j hj)) (fun j hj => hsubset _ (hloopOwned j hj))
    (fun j hj => hsubset _ (hshortOwned j hj)) (fun j hj => hsubset _ (hprepareOwned j hj))
    (fun j hj => hsubset _ (hcallOwned j hj)) (fun j hj => hsubset _ (hreloadOwned j hj))
    (fun j hj => hsubset _ (hreturnOwned j hj))
    (by simpa only [hspF] using hstackOwned)
    (by simpa only [hmapF] using fun j hj => hsubset _ (hsourceOwned j hj))
    (by simpa only [hmapF] using fun j hj => hsubset _ (hmapOwned j hj))
    (fun j hj => hsubset _ (hpayloadOwned j hj))
    (by simpa only [hcallAddr] using hcallDisjoint) (by simpa only [hspF] using hspillDisjoint)
    hslot (by change (f.regs.rsp-8).toNat % 16 = 8; rw [hcallSP,stack_align_sub64]; exact halign)
    (hallocAvailable f hmemF hspF hallocSize) hallocContract
    (by
      intro g pointer hspG hsrc hdest hbytes
      exact havailable g pointer (hspG.trans hcallSP) hsrc hdest hbytes)
    (by omega) hstartF hlenF hallocSize hcounter
    (by rw [hmapF,loadInt_frame _ 8 hframeF hmapOwned]; exact hm.payloadPointer)
    hreadF hreadPayloadF (by simpa only [hspF] using hcontract) hstackF)
  intro result hr
  exact ⟨ArrayReturn.rebase (caller := d) (before := f.dmem) hr.1 hsubset hframeF,hr.2⟩


/-- The complete private slice helper has a uniform finite bound for every
clamped byte range, including both external runtime summaries. -/
theorem slice_helper_all_bound (start len : Nat) : 53+8*min len (16-start) ≤ 181 := by
  have hmin := Nat.min_le_right len (16-start)
  omega

end Mochi.Machine.Mmap
