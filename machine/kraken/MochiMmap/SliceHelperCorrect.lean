import MochiMmap.SliceHelperAll
import MochiMmap.SliceSetupEngine
import MochiMmap.SliceReturnEngine

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The full private helper refines the original slice for every Nat offset
and length in the fetched mixed engine with two declared runtime entries. -/
theorem slice_vex_helper_concrete
    (owned resources : BitVec 64 → Prop) (available allocAvailable : MachineData → Prop) (runtime allocator : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (i n : Nat) (argI argN object : UInt64) (d : MachineData) (base entry allocEntry stop : Int64) (payload size : UInt64) (a b c z aa ab ac az : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcPrefix : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
    (hcAlloc : BytesAt d.dmem (base+53).toBitVec [0xe8,aa,ab,ac,az])
    (htAlloc : allocEntry = base+58+rel32Offset aa ab ac az)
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
    (hallocOutside : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ allocEntry)
    (hruntimeOutside : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ entry)
    (hRuntimeSeparate : allocEntry ≠ entry)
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
    runsWith (runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime) stop
      (fun t => ArrayReturn owned d (m.slice i n) t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some (m.slice i n).size ∧
        t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0)
      (53+8*min (m.slice i n).size (16-(min i m.model.size))) ⟨d,base⟩ := by
  let execute := runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime
  have hdispatch (e : MachineData) (pc : Nat) (hp : pc < 225) :
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩ := by
    change runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime _ = _
    rw [runtimeEngine_code _ entry runtime _ (hruntimeOutside pc hp)]
    exact runtimeEngine_code _ allocEntry allocator _ (hallocOutside pc hp)
  have hcallScalar (e : MachineData) (pc : Int64) (x y z w : UInt8)
      (hc : BytesAt e.dmem pc.toBitVec [0xe8,x,y,z,w]) :
      stepLegacyVectorUsing fetchF ⟨e,pc⟩ = stepWith fetchF ⟨e,pc⟩ := by
    have hfirst : e.dmem.get? pc.toBitVec = some 0xe8 := by
      simpa only [BitVec.add_zero,List.getElem!_cons_zero] using hc 0 (by simp)
    exact stepLegacy_nonprefix fetchF ⟨e,pc⟩ 0xe8 hfirst
      (by decide) (by decide) (by decide) (by decide)
  refine slice_vex_helper_all execute owned resources available allocAvailable runtime allocator m i n argI argN
    object d base entry allocEntry stop payload size a b c z aa ab ac az w8 w16 w24 w32 w64 returnWord ?_ ?_
    ?_ hcPrefix hcAlloc htAlloc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcHeader hcSetup hcLoop hcShort hcPrepare hcCall
    hcReload hcReturn ht hs hsEntry hsAlloc hprefixOwned hallocOwned hsizeOwned hheaderOwned hsetupOwned
    hloopOwned hshortOwned hprepareOwned hcallOwned hreloadOwned hreturnOwned hstackOwned hsourceOwned
    hmapOwned hpayloadOwned hsubset hsaveDisjoint hcallDisjoint hspillDisjoint h8 h16 h24 h32 h64 hreturnWord
    hreturnValue halign hallocAvailable hallocContract havailable hm hsizeLogical hbound hi hn hargI hargN
    hcontract
  · intro e pc hp hc
    rw [hdispatch e pc (by omega)]
    exact slice_prefix_scalar e base pc hp hc
  · intro e hc
    have he := hdispatch e 53 (by decide)
    change execute ⟨e,base+53⟩ = stepLegacyVectorUsing fetchF ⟨e,base+53⟩ at he
    rw [he]
    exact hcallScalar e (base+53) aa ab ac az hc
  · intro e
    change runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime _ = _
    rw [runtimeEngine_code _ entry runtime ⟨e,allocEntry⟩ hRuntimeSeparate]
    exact runtimeEngine_call _ allocEntry allocator ⟨e,allocEntry⟩ rfl
  · intro e pc hp _
    exact hdispatch e pc (by simp at hp; omega)
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact slice_vex_setup_scalar e base pc hp hc
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact slice_copy_scalar e base pc (by simp at hp; omega) (by simp at hp; omega) hc
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact slice_short_return_scalar e base pc hp hc
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact slice_payload_prefix_scalar e base pc (by simp at hp; omega) (by simp at hp; omega) hc
  · intro e hc
    have he := hdispatch e 201 (by decide)
    change execute ⟨e,base+201⟩ = stepLegacyVectorUsing fetchF ⟨e,base+201⟩ at he
    rw [he]
    exact hcallScalar e (base+201) a b c z hc
  · intro e
    exact runtimeEngine_call _ entry runtime ⟨e,entry⟩ rfl
  · intro e hc
    have he := hdispatch e 206 (by decide)
    change execute ⟨e,base+206⟩ = stepLegacyVectorUsing fetchF ⟨e,base+206⟩ at he
    rw [he]
    exact slice_payload_reload_scalar e base hc
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact slice_payload_return_scalar e base pc hp hc

/-- The full private helper refines the original slice for every Nat offset
and length in the fetched mixed engine with two declared runtime entries. -/
theorem slice_legacy_helper_concrete
    (owned resources : BitVec 64 → Prop) (available allocAvailable : MachineData → Prop) (runtime allocator : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (i n : Nat) (argI argN object : UInt64) (d : MachineData) (base entry allocEntry stop : Int64) (payload size : UInt64) (a b c z aa ab ac az : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcPrefix : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
    (hcAlloc : BytesAt d.dmem (base+53).toBitVec [0xe8,aa,ab,ac,az])
    (htAlloc : allocEntry = base+58+rel32Offset aa ab ac az)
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
    (hallocOutside : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ allocEntry)
    (hruntimeOutside : ∀ pc : Nat, pc < 225 → base+.ofNat pc ≠ entry)
    (hRuntimeSeparate : allocEntry ≠ entry)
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
    runsWith (runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime) stop
      (fun t => ArrayReturn owned d (m.slice i n) t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some (m.slice i n).size ∧
        t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0)
      (53+8*min (m.slice i n).size (16-(min i m.model.size))) ⟨d,base⟩ := by
  let execute := runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime
  have hdispatch (e : MachineData) (pc : Nat) (hp : pc < 225) :
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩ := by
    change runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime _ = _
    rw [runtimeEngine_code _ entry runtime _ (hruntimeOutside pc hp)]
    exact runtimeEngine_code _ allocEntry allocator _ (hallocOutside pc hp)
  have hcallScalar (e : MachineData) (pc : Int64) (x y z w : UInt8)
      (hc : BytesAt e.dmem pc.toBitVec [0xe8,x,y,z,w]) :
      stepLegacyVectorUsing fetchF ⟨e,pc⟩ = stepWith fetchF ⟨e,pc⟩ := by
    have hfirst : e.dmem.get? pc.toBitVec = some 0xe8 := by
      simpa only [BitVec.add_zero,List.getElem!_cons_zero] using hc 0 (by simp)
    exact stepLegacy_nonprefix fetchF ⟨e,pc⟩ 0xe8 hfirst
      (by decide) (by decide) (by decide) (by decide)
  refine slice_legacy_helper_all execute owned resources available allocAvailable runtime allocator m i n argI argN
    object d base entry allocEntry stop payload size a b c z aa ab ac az w8 w16 w24 w32 w64 returnWord ?_ ?_
    ?_ hcPrefix hcAlloc htAlloc ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcHeader hcSetup hcLoop hcShort hcPrepare hcCall
    hcReload hcReturn ht hs hsEntry hsAlloc hprefixOwned hallocOwned hsizeOwned hheaderOwned hsetupOwned
    hloopOwned hshortOwned hprepareOwned hcallOwned hreloadOwned hreturnOwned hstackOwned hsourceOwned
    hmapOwned hpayloadOwned hsubset hsaveDisjoint hcallDisjoint hspillDisjoint h8 h16 h24 h32 h64 hreturnWord
    hreturnValue halign hallocAvailable hallocContract havailable hm hsizeLogical hbound hi hn hargI hargN
    hcontract
  · intro e pc hp hc
    rw [hdispatch e pc (by omega)]
    exact slice_prefix_scalar e base pc hp hc
  · intro e hc
    have he := hdispatch e 53 (by decide)
    change execute ⟨e,base+53⟩ = stepLegacyVectorUsing fetchF ⟨e,base+53⟩ at he
    rw [he]
    exact hcallScalar e (base+53) aa ab ac az hc
  · intro e
    change runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime _ = _
    rw [runtimeEngine_code _ entry runtime ⟨e,allocEntry⟩ hRuntimeSeparate]
    exact runtimeEngine_call _ allocEntry allocator ⟨e,allocEntry⟩ rfl
  · intro e pc hp _
    exact hdispatch e pc (by simp at hp; omega)
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact slice_legacy_setup_scalar e base pc hp hc
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact slice_copy_scalar e base pc (by simp at hp; omega) (by simp at hp; omega) hc
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact slice_short_return_scalar e base pc hp hc
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact slice_payload_prefix_scalar e base pc (by simp at hp; omega) (by simp at hp; omega) hc
  · intro e hc
    have he := hdispatch e 201 (by decide)
    change execute ⟨e,base+201⟩ = stepLegacyVectorUsing fetchF ⟨e,base+201⟩ at he
    rw [he]
    exact hcallScalar e (base+201) a b c z hc
  · intro e
    exact runtimeEngine_call _ entry runtime ⟨e,entry⟩ rfl
  · intro e hc
    have he := hdispatch e 206 (by decide)
    change execute ⟨e,base+206⟩ = stepLegacyVectorUsing fetchF ⟨e,base+206⟩ at he
    rw [he]
    exact slice_payload_reload_scalar e base hc
  · intro e pc hp hc
    rw [hdispatch e pc (by simp at hp; omega)]
    exact slice_payload_return_scalar e base pc hp hc

end Mochi.Machine.Mmap
