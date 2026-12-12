import MochiMmap.SliceHelperCorrect
import MochiMmap.SliceEntryEngine
import MochiMmap.SliceEntryFrame
import MochiMmap.ModelValue

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The exported compiled model returns the exact existing mapped-model
ByteArray, including its initialized header and original caller frame. -/
theorem model_vex_entry_all
    (owned resources : BitVec 64 → Prop) (available allocAvailable : MachineData → Prop) (runtime allocator : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (d : MachineData) (wrapperBase coreBase entry allocEntry stop : Int64) (map payload : UInt64) (ta tb tc tz a b c z aa ab ac az : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcWrapper : BytesAt d.dmem wrapperBase.toBitVec modelEntryBytes)
    (hcTail : BytesAt d.dmem (wrapperBase+20).toBitVec [0xe9,ta,tb,tc,tz])
    (htTail : coreBase = wrapperBase+25+rel32Offset ta tb tc tz)
    (hcPrefix : BytesAt d.dmem coreBase.toBitVec sliceBodyPrefixBytes)
    (hcAlloc : BytesAt d.dmem (coreBase+53).toBitVec [0xe8,aa,ab,ac,az])
    (htAlloc : allocEntry = coreBase+58+rel32Offset aa ab ac az)
    (hcHeader : BytesAt d.dmem (coreBase+58).toBitVec vexHeaderBytes)
    (hcSetup : BytesAt d.dmem (coreBase+90).toBitVec sliceVexSetupBytes)
    (hcLoop : BytesAt d.dmem (coreBase+128).toBitVec sliceCopyLoopBytes)
    (hcShort : BytesAt d.dmem (coreBase+156).toBitVec sliceShortReturnBytes)
    (hcPrepare : BytesAt d.dmem (coreBase+176).toBitVec slicePayloadPrefixBytes)
    (hcCall : BytesAt d.dmem (coreBase+201).toBitVec [0xe8,a,b,c,z])
    (hcReload : BytesAt d.dmem (coreBase+206).toBitVec slicePayloadReloadBytes)
    (hcReturn : BytesAt d.dmem (coreBase+211).toBitVec slicePayloadReturnBytes)
    (ht : entry = coreBase+206+rel32Offset a b c z)
    (hsCore : ∀ pc : Nat, pc < 225 → coreBase+.ofNat pc ≠ stop) (hsEntry : entry ≠ stop) (hsAlloc : allocEntry ≠ stop)
    (hallocOutside : ∀ pc : Nat, pc < 225 → coreBase+.ofNat pc ≠ allocEntry)
    (hruntimeOutside : ∀ pc : Nat, pc < 225 → coreBase+.ofNat pc ≠ entry)
    (hsWrapper : ∀ pc : Nat, pc < 25 → wrapperBase+.ofNat pc ≠ stop)
    (hallocWrapper : ∀ pc : Nat, pc < 25 → wrapperBase+.ofNat pc ≠ allocEntry)
    (hruntimeWrapper : ∀ pc : Nat, pc < 25 → wrapperBase+.ofNat pc ≠ entry)
    (hRuntimeSeparate : allocEntry ≠ entry)
    (hprefixOwned : ∀ j, j < sliceBodyPrefixBytes.length → owned (coreBase.toBitVec+BitVec.ofNat 64 j))
    (hallocOwned : ∀ j, j < 5 → owned ((coreBase+53).toBitVec+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (map.toBitVec+8#64+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((coreBase+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((coreBase+90).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((coreBase+128).toBitVec+BitVec.ofNat 64 j))
    (hshortOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((coreBase+156).toBitVec+BitVec.ofNat 64 j))
    (hprepareOwned : ∀ j, j < slicePayloadPrefixBytes.length → owned ((coreBase+176).toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((coreBase+201).toBitVec+BitVec.ofNat 64 j))
    (hreloadOwned : ∀ j, j < slicePayloadReloadBytes.length → owned ((coreBase+206).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < slicePayloadReturnBytes.length → owned ((coreBase+211).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      resources ((sliceSavedData d).regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < min m.model.size 16 →
      owned (map.toBitVec+BitVec.ofNat 64 j+16#64))
    (hmapOwned : ∀ j, j < 8 → owned (map.toBitVec+BitVec.ofNat 64 j))
    (hpayloadOwned : ∀ j, j < m.model.size-min m.model.size 16 →
      owned (payload.toBitVec+BitVec.ofNat 64 (min m.model.size 16)+BitVec.ofNat 64 j))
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
      e.regs.rsp = (sliceSavedData d).regs.rsp → e.regs.rdi.toNat = m.model.size+24 →
      allocAvailable (nearCallData e (coreBase+58)))
    (hallocContract : AllocAbiContract resources allocAvailable allocEntry allocator)
    (havailable : ∀ (e : MachineData) (pointer : UInt64), e.regs.rsp = d.regs.rsp-64 →
      e.regs.rsi.toBitVec = payload.toBitVec+BitVec.ofNat 64 (min m.model.size 16) →
      e.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 (min m.model.size 16)+24#64 →
      e.regs.rdx.toNat = m.model.size-min m.model.size 16 → available e)
    (hm : Represents m d map payload)
    (hcontract : ∀ pointer : UInt64, MemcpyContract
      (fun p => ((resources p ∨ ∃ j, j < 24 ∧ p = pointer.toBitVec+BitVec.ofNat 64 j) ∨
        ∃ j, j < min m.model.size 16 ∧
        p = pointer.toBitVec+BitVec.ofNat 64 j+24#64) ∨
        ∃ j, j < 8 ∧ p = (sliceSavedData d).regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
      available entry runtime)
    :
    runsWith (runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime) stop
      (fun t => ArrayReturn owned d m.model t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some m.model.size ∧
        t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0)
      (63+8*min m.model.size 16) ⟨d,wrapperBase⟩ := by
  let execute := runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime
  have hdispatch (e : MachineData) (pc : Nat) (hp : pc < 25) :
      execute ⟨e,wrapperBase+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,wrapperBase+.ofNat pc⟩ := by
    change runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime _ = _
    rw [runtimeEngine_code _ entry runtime _ (hruntimeWrapper pc hp)]
    exact runtimeEngine_code _ allocEntry allocator _ (hallocWrapper pc hp)
  apply runsWith_fuel_mono (n := (53+8*min m.model.size 16)+10) (by omega)
  refine model_entry_loaded execute d wrapperBase coreBase stop map m.model.size.toUInt64 ta tb tc tz
    (53+8*min m.model.size 16) _ ?_ ?_ hcWrapper hcTail htTail hsWrapper
    hm.2.tag hm.2.mapPointer hm.2.sizeWord ?_
  · intro e pc hp hc
    rw [hdispatch e pc (by omega)]
    exact model_entry_scalar e wrapperBase pc hp hc
  · intro e hc
    have he := hdispatch e 20 (by decide)
    change execute ⟨e,wrapperBase+20⟩ = stepLegacyVectorUsing fetchF ⟨e,wrapperBase+20⟩ at he
    rw [he]
    exact slice_tail_scalar e (wrapperBase+20) ta tb tc tz hc
  · intro e hf hmap hstart hlen
    have hsizeNat : m.model.size.toUInt64.toNat = m.model.size := by
      have hbound := hm.1
      simp [Nat.toUInt64,Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
    have hmE : MapMemory e.dmem d.regs.rdi e.regs.rdi payload m.model.size.toUInt64
        (fun j => m.model[j.toNat]?.getD 0) := by
      rw [hf.memory,hmap]
      exact hm.2
    have hargN := NatArgument.scalar_input m.model.size hm.1
    have hoffset : m.model.size.toUInt64 = offsetWord (UInt64.ofNat (2*m.model.size+1)) := by
      exact (hargN.scalar_offset hm.1).symm
    have hcore := slice_vex_helper_concrete owned resources available allocAvailable
      runtime allocator m 0 m.model.size 1 (UInt64.ofNat (2*m.model.size+1)) d.regs.rdi e
      coreBase entry allocEntry stop payload m.model.size.toUInt64 a b c z aa ab ac az
      w8 w16 w24 w32 w64 returnWord
      (by simpa only [hf.memory] using hcPrefix) (by simpa only [hf.memory] using hcAlloc) htAlloc
      (by simpa only [hf.memory] using hcHeader) (by simpa only [hf.memory] using hcSetup)
      (by simpa only [hf.memory] using hcLoop) (by simpa only [hf.memory] using hcShort)
      (by simpa only [hf.memory] using hcPrepare) (by simpa only [hf.memory] using hcCall)
      (by simpa only [hf.memory] using hcReload) (by simpa only [hf.memory] using hcReturn)
      ht hsCore hsEntry hsAlloc hallocOutside hruntimeOutside hRuntimeSeparate
      hprefixOwned hallocOwned (by simpa only [hmap] using hsizeOwned)
      hheaderOwned hsetupOwned hloopOwned hshortOwned hprepareOwned hcallOwned hreloadOwned hreturnOwned
      (by simpa only [hf.slice_saved_rsp] using hstackOwned)
      (by simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,Nat.zero_add,hmap] using hsourceOwned)
      (by simpa only [hmap] using hmapOwned)
      (by simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,Nat.zero_add] using hpayloadOwned) hsubset
      (by simpa only [hf.stack] using hsaveDisjoint) (by simpa only [hf.stack] using hcallDisjoint)
      (by simpa only [hf.slice_saved_rsp] using hspillDisjoint)
      (by simpa only [hf.memory,hf.stack] using h8) (by simpa only [hf.memory,hf.stack] using h16)
      (by simpa only [hf.memory,hf.stack] using h24) (by simpa only [hf.memory,hf.stack] using h32)
      (by simpa only [hf.memory,hf.stack] using h64) (by simpa only [hf.memory,hf.stack] using hreturnWord)
      hreturnValue (by simpa only [hf.stack] using halign)
      (fun f hmem hsp hrequested => hallocAvailable f (hmem.trans hf.slice_saved_memory)
        (hsp.trans hf.slice_saved_rsp) (by simpa only [slice_whole] using hrequested)) hallocContract
      (by
        intro f pointer hsp hsrc hdest hbytes
        apply havailable f pointer (by simpa only [hf.stack] using hsp)
        · simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,Nat.zero_add] using hsrc
        · simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,Nat.zero_add] using hdest
        · simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,Nat.zero_add] using hbytes)
      hmE hsizeNat (by simpa only [hsizeNat] using hm.1) (NatArgument.scalar_input 0 (by decide)) hargN
      (by simpa only [show offsetWord (1:UInt64) = 0 by decide] using hstart)
      (hlen.trans hoffset)
      (by simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,hf.slice_saved_rsp] using hcontract)
    simp only [slice_whole,Nat.zero_min,Nat.sub_zero] at hcore
    apply runsWith_post_mono (h := hcore)
    intro result hr
    exact ⟨ArrayReturn.word_frame hf hr.1,hr.2⟩

/-- The exported compiled model returns the exact existing mapped-model
ByteArray, including its initialized header and original caller frame. -/
theorem model_legacy_entry_all
    (owned resources : BitVec 64 → Prop) (available allocAvailable : MachineData → Prop) (runtime allocator : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (d : MachineData) (wrapperBase coreBase entry allocEntry stop : Int64) (map payload : UInt64) (ta tb tc tz a b c z aa ab ac az : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcWrapper : BytesAt d.dmem wrapperBase.toBitVec modelEntryBytes)
    (hcTail : BytesAt d.dmem (wrapperBase+20).toBitVec [0xe9,ta,tb,tc,tz])
    (htTail : coreBase = wrapperBase+25+rel32Offset ta tb tc tz)
    (hcPrefix : BytesAt d.dmem coreBase.toBitVec sliceBodyPrefixBytes)
    (hcAlloc : BytesAt d.dmem (coreBase+53).toBitVec [0xe8,aa,ab,ac,az])
    (htAlloc : allocEntry = coreBase+58+rel32Offset aa ab ac az)
    (hcHeader : BytesAt d.dmem (coreBase+58).toBitVec legacyHeaderBytes)
    (hcSetup : BytesAt d.dmem (coreBase+89).toBitVec sliceLegacySetupBytes)
    (hcLoop : BytesAt d.dmem (coreBase+128).toBitVec sliceCopyLoopBytes)
    (hcShort : BytesAt d.dmem (coreBase+156).toBitVec sliceShortReturnBytes)
    (hcPrepare : BytesAt d.dmem (coreBase+176).toBitVec slicePayloadPrefixBytes)
    (hcCall : BytesAt d.dmem (coreBase+201).toBitVec [0xe8,a,b,c,z])
    (hcReload : BytesAt d.dmem (coreBase+206).toBitVec slicePayloadReloadBytes)
    (hcReturn : BytesAt d.dmem (coreBase+211).toBitVec slicePayloadReturnBytes)
    (ht : entry = coreBase+206+rel32Offset a b c z)
    (hsCore : ∀ pc : Nat, pc < 225 → coreBase+.ofNat pc ≠ stop) (hsEntry : entry ≠ stop) (hsAlloc : allocEntry ≠ stop)
    (hallocOutside : ∀ pc : Nat, pc < 225 → coreBase+.ofNat pc ≠ allocEntry)
    (hruntimeOutside : ∀ pc : Nat, pc < 225 → coreBase+.ofNat pc ≠ entry)
    (hsWrapper : ∀ pc : Nat, pc < 25 → wrapperBase+.ofNat pc ≠ stop)
    (hallocWrapper : ∀ pc : Nat, pc < 25 → wrapperBase+.ofNat pc ≠ allocEntry)
    (hruntimeWrapper : ∀ pc : Nat, pc < 25 → wrapperBase+.ofNat pc ≠ entry)
    (hRuntimeSeparate : allocEntry ≠ entry)
    (hprefixOwned : ∀ j, j < sliceBodyPrefixBytes.length → owned (coreBase.toBitVec+BitVec.ofNat 64 j))
    (hallocOwned : ∀ j, j < 5 → owned ((coreBase+53).toBitVec+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (map.toBitVec+8#64+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((coreBase+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((coreBase+89).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((coreBase+128).toBitVec+BitVec.ofNat 64 j))
    (hshortOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((coreBase+156).toBitVec+BitVec.ofNat 64 j))
    (hprepareOwned : ∀ j, j < slicePayloadPrefixBytes.length → owned ((coreBase+176).toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((coreBase+201).toBitVec+BitVec.ofNat 64 j))
    (hreloadOwned : ∀ j, j < slicePayloadReloadBytes.length → owned ((coreBase+206).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < slicePayloadReturnBytes.length → owned ((coreBase+211).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      resources ((sliceSavedData d).regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < min m.model.size 16 →
      owned (map.toBitVec+BitVec.ofNat 64 j+16#64))
    (hmapOwned : ∀ j, j < 8 → owned (map.toBitVec+BitVec.ofNat 64 j))
    (hpayloadOwned : ∀ j, j < m.model.size-min m.model.size 16 →
      owned (payload.toBitVec+BitVec.ofNat 64 (min m.model.size 16)+BitVec.ofNat 64 j))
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
      e.regs.rsp = (sliceSavedData d).regs.rsp → e.regs.rdi.toNat = m.model.size+24 →
      allocAvailable (nearCallData e (coreBase+58)))
    (hallocContract : AllocAbiContract resources allocAvailable allocEntry allocator)
    (havailable : ∀ (e : MachineData) (pointer : UInt64), e.regs.rsp = d.regs.rsp-64 →
      e.regs.rsi.toBitVec = payload.toBitVec+BitVec.ofNat 64 (min m.model.size 16) →
      e.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 (min m.model.size 16)+24#64 →
      e.regs.rdx.toNat = m.model.size-min m.model.size 16 → available e)
    (hm : Represents m d map payload)
    (hcontract : ∀ pointer : UInt64, MemcpyContract
      (fun p => ((resources p ∨ ∃ j, j < 24 ∧ p = pointer.toBitVec+BitVec.ofNat 64 j) ∨
        ∃ j, j < min m.model.size 16 ∧
        p = pointer.toBitVec+BitVec.ofNat 64 j+24#64) ∨
        ∃ j, j < 8 ∧ p = (sliceSavedData d).regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
      available entry runtime)
    :
    runsWith (runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime) stop
      (fun t => ArrayReturn owned d m.model t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some m.model.size ∧
        t.data.regs.rax.toNat % 8 = 0 ∧ t.data.regs.rax ≠ 0)
      (63+8*min m.model.size 16) ⟨d,wrapperBase⟩ := by
  let execute := runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime
  have hdispatch (e : MachineData) (pc : Nat) (hp : pc < 25) :
      execute ⟨e,wrapperBase+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,wrapperBase+.ofNat pc⟩ := by
    change runtimeEngine (runtimeEngine (stepLegacyVectorUsing fetchF) allocEntry allocator) entry runtime _ = _
    rw [runtimeEngine_code _ entry runtime _ (hruntimeWrapper pc hp)]
    exact runtimeEngine_code _ allocEntry allocator _ (hallocWrapper pc hp)
  apply runsWith_fuel_mono (n := (53+8*min m.model.size 16)+10) (by omega)
  refine model_entry_loaded execute d wrapperBase coreBase stop map m.model.size.toUInt64 ta tb tc tz
    (53+8*min m.model.size 16) _ ?_ ?_ hcWrapper hcTail htTail hsWrapper
    hm.2.tag hm.2.mapPointer hm.2.sizeWord ?_
  · intro e pc hp hc
    rw [hdispatch e pc (by omega)]
    exact model_entry_scalar e wrapperBase pc hp hc
  · intro e hc
    have he := hdispatch e 20 (by decide)
    change execute ⟨e,wrapperBase+20⟩ = stepLegacyVectorUsing fetchF ⟨e,wrapperBase+20⟩ at he
    rw [he]
    exact slice_tail_scalar e (wrapperBase+20) ta tb tc tz hc
  · intro e hf hmap hstart hlen
    have hsizeNat : m.model.size.toUInt64.toNat = m.model.size := by
      have hbound := hm.1
      simp [Nat.toUInt64,Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
    have hmE : MapMemory e.dmem d.regs.rdi e.regs.rdi payload m.model.size.toUInt64
        (fun j => m.model[j.toNat]?.getD 0) := by
      rw [hf.memory,hmap]
      exact hm.2
    have hargN := NatArgument.scalar_input m.model.size hm.1
    have hoffset : m.model.size.toUInt64 = offsetWord (UInt64.ofNat (2*m.model.size+1)) := by
      exact (hargN.scalar_offset hm.1).symm
    have hcore := slice_legacy_helper_concrete owned resources available allocAvailable
      runtime allocator m 0 m.model.size 1 (UInt64.ofNat (2*m.model.size+1)) d.regs.rdi e
      coreBase entry allocEntry stop payload m.model.size.toUInt64 a b c z aa ab ac az
      w8 w16 w24 w32 w64 returnWord
      (by simpa only [hf.memory] using hcPrefix) (by simpa only [hf.memory] using hcAlloc) htAlloc
      (by simpa only [hf.memory] using hcHeader) (by simpa only [hf.memory] using hcSetup)
      (by simpa only [hf.memory] using hcLoop) (by simpa only [hf.memory] using hcShort)
      (by simpa only [hf.memory] using hcPrepare) (by simpa only [hf.memory] using hcCall)
      (by simpa only [hf.memory] using hcReload) (by simpa only [hf.memory] using hcReturn)
      ht hsCore hsEntry hsAlloc hallocOutside hruntimeOutside hRuntimeSeparate
      hprefixOwned hallocOwned (by simpa only [hmap] using hsizeOwned)
      hheaderOwned hsetupOwned hloopOwned hshortOwned hprepareOwned hcallOwned hreloadOwned hreturnOwned
      (by simpa only [hf.slice_saved_rsp] using hstackOwned)
      (by simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,Nat.zero_add,hmap] using hsourceOwned)
      (by simpa only [hmap] using hmapOwned)
      (by simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,Nat.zero_add] using hpayloadOwned) hsubset
      (by simpa only [hf.stack] using hsaveDisjoint) (by simpa only [hf.stack] using hcallDisjoint)
      (by simpa only [hf.slice_saved_rsp] using hspillDisjoint)
      (by simpa only [hf.memory,hf.stack] using h8) (by simpa only [hf.memory,hf.stack] using h16)
      (by simpa only [hf.memory,hf.stack] using h24) (by simpa only [hf.memory,hf.stack] using h32)
      (by simpa only [hf.memory,hf.stack] using h64) (by simpa only [hf.memory,hf.stack] using hreturnWord)
      hreturnValue (by simpa only [hf.stack] using halign)
      (fun f hmem hsp hrequested => hallocAvailable f (hmem.trans hf.slice_saved_memory)
        (hsp.trans hf.slice_saved_rsp) (by simpa only [slice_whole] using hrequested)) hallocContract
      (by
        intro f pointer hsp hsrc hdest hbytes
        apply havailable f pointer (by simpa only [hf.stack] using hsp)
        · simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,Nat.zero_add] using hsrc
        · simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,Nat.zero_add] using hdest
        · simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,Nat.zero_add] using hbytes)
      hmE hsizeNat (by simpa only [hsizeNat] using hm.1) (NatArgument.scalar_input 0 (by decide)) hargN
      (by simpa only [show offsetWord (1:UInt64) = 0 by decide] using hstart)
      (hlen.trans hoffset)
      (by simpa only [slice_whole,Nat.zero_min,Nat.sub_zero,hf.slice_saved_rsp] using hcontract)
    simp only [slice_whole,Nat.zero_min,Nat.sub_zero] at hcore
    apply runsWith_post_mono (h := hcore)
    intro result hr
    exact ⟨ArrayReturn.word_frame hf hr.1,hr.2⟩


/-- The complete exported model copy has a uniform finite bound including
both runtime summaries and every actual wrapper/helper instruction. -/
theorem model_entry_all_bound (len : Nat) : 63+8*min len 16 ≤ 191 := by
  have hmin := Nat.min_le_right len 16
  omega

end Mochi.Machine.Mmap
