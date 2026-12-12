import MochiMmap.SliceHeaderHelper
import MochiMmap.SliceEntryEngine
import MochiMmap.SliceEntryFrame

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The exported compiled slice entry refines the unchanged Lean body for every
nonempty slice contained in the saved header, including its full array header. -/
theorem slice_vex_header_entry (owned resources : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (i n : Nat) (d : MachineData)
    (wrapperBase coreBase entry stop : Int64) (map payload : UInt64)
    (ta tb tc tz aa ab ac az : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcWrapper : BytesAt d.dmem wrapperBase.toBitVec sliceEntryBytes)
    (hcTail : BytesAt d.dmem (wrapperBase+55).toBitVec [0xe9,ta,tb,tc,tz])
    (htTail : coreBase = wrapperBase+60+rel32Offset ta tb tc tz)
    (hcPrefix : BytesAt d.dmem coreBase.toBitVec sliceBodyPrefixBytes)
    (hcCall : BytesAt d.dmem (coreBase+53).toBitVec [0xe8,aa,ab,ac,az])
    (htCall : entry = coreBase+58+rel32Offset aa ab ac az)
    (hcHeader : BytesAt d.dmem (coreBase+58).toBitVec vexHeaderBytes)
    (hcSetup : BytesAt d.dmem (coreBase+90).toBitVec sliceVexSetupBytes)
    (hcLoop : BytesAt d.dmem (coreBase+128).toBitVec sliceCopyLoopBytes)
    (hcReturn : BytesAt d.dmem (coreBase+156).toBitVec sliceShortReturnBytes)
    (hprefixOwned : ∀ j, j < sliceBodyPrefixBytes.length → owned (coreBase.toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((coreBase+53).toBitVec+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((coreBase+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((coreBase+90).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((coreBase+128).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((coreBase+156).toBitVec+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (map.toBitVec+8#64+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < (m.slice i n).size → owned
      (map.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)+16#64))
    (hsubset : ∀ p, owned p → resources p)
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      resources ((sliceSavedData d).regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsaveDisjoint : ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (hcallDisjoint : ∀ p, resources p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-64#64+BitVec.ofNat 64 j)
    (hsWrapper : ∀ pc : Nat, pc < 60 → wrapperBase+.ofNat pc ≠ stop)
    (hentryWrapper : ∀ pc : Nat, pc < 60 → wrapperBase+.ofNat pc ≠ entry)
    (hsCore : ∀ pc : Nat, pc < 170 → coreBase+.ofNat pc ≠ stop)
    (hentryCore : ∀ pc : Nat, pc < 170 → coreBase+.ofNat pc ≠ entry) (hsEntry : entry ≠ stop)
    (h8 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-32#64) 8 = some w32)
    (h64 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-64#64) 8 = some w64)
    (hreturnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some returnWord)
    (hreturnValue : BitVec.ofInt 64 returnWord = stop.toBitVec) (halign : d.regs.rsp.toNat % 16 = 8)
    (hm : Represents m d map payload) (hi : NatArgument i d.regs.rsi) (hn : NatArgument n d.regs.rdx)
    (hheader : min i m.model.size+(m.slice i n).size ≤ 16) (hnonempty : 0 < (m.slice i n).size)
    (havailable : ∀ e : MachineData, e.dmem = (sliceSavedData d).dmem →
      e.regs.rsp = (sliceSavedData d).regs.rsp → e.regs.rdi.toNat = (m.slice i n).size+24 →
      available (nearCallData e (coreBase+58)))
    (hcontract : AllocContract resources available entry runtime) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop
      (fun t => ArrayReturn owned d (m.slice i n) t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some (m.slice i n).size)
      (60+8*(m.slice i n).size) ⟨d,wrapperBase⟩ := by
  apply runsWith_fuel_mono (n := (40+8*(m.slice i n).size)+20) (by omega)
  refine slice_entry_loaded (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    d wrapperBase coreBase stop map ta tb tc tz (40+8*(m.slice i n).size) _ ?_ ?_ hcWrapper hcTail htTail hsWrapper
    hm.2.tag hm.2.mapPointer ?_
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,wrapperBase+.ofNat pc⟩ (hentryWrapper pc (by omega))]
    exact slice_entry_scalar e wrapperBase pc hp hbytes
  · intro e hbytes
    have hneq : wrapperBase+55 ≠ entry := by
      simpa only [show (.ofNat 55 : Int64)=55 by rfl] using hentryWrapper 55 (by decide)
    rw [runtimeEngine_code _ entry runtime ⟨e,wrapperBase+55⟩ hneq]
    exact slice_tail_scalar e (wrapperBase+55) ta tb tc tz hbytes
  · intro e hf hmap hstart hlen
    have hsizeNat : m.model.size.toUInt64.toNat = m.model.size := by
      have hbound := hm.1
      simp [Nat.toUInt64,Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
    have hmE : MapMemory e.dmem d.regs.rdi e.regs.rdi payload m.model.size.toUInt64
        (fun j => m.model[j.toNat]?.getD 0) := by
      rw [hf.memory,hmap]
      exact hm.2
    apply runsWith_post_mono (h := slice_vex_header_helper owned resources available runtime m i n
      d.regs.rsi d.regs.rdx d.regs.rdi payload e coreBase entry stop m.model.size.toUInt64
      aa ab ac az w8 w16 w24 w32 w64 returnWord
      (by simpa only [hf.memory] using hcPrefix) (by simpa only [hf.memory] using hcCall) htCall
      (by simpa only [hf.memory] using hcHeader) (by simpa only [hf.memory] using hcSetup)
      (by simpa only [hf.memory] using hcLoop) (by simpa only [hf.memory] using hcReturn)
      hprefixOwned hcallOwned hheaderOwned hsetupOwned hloopOwned hreturnOwned
      (by simpa only [hmap] using hsizeOwned) (by simpa only [hmap] using hsourceOwned) hsubset
      (by simpa only [hf.slice_saved_rsp] using hstackOwned)
      (by simpa only [hf.stack] using hsaveDisjoint) (by simpa only [hf.stack] using hcallDisjoint)
      hsCore hentryCore hsEntry (by simpa only [hf.memory,hf.stack] using h8)
      (by simpa only [hf.memory,hf.stack] using h16) (by simpa only [hf.memory,hf.stack] using h24)
      (by simpa only [hf.memory,hf.stack] using h32) (by simpa only [hf.memory,hf.stack] using h64)
      (by simpa only [hf.memory,hf.stack] using hreturnWord) hreturnValue
      (by simpa only [hf.stack] using halign) hmE hsizeNat (by simpa only [hsizeNat] using hm.1)
      hi hn hstart hlen hheader hnonempty ?_ hcontract)
    · intro result hr
      exact ⟨ArrayReturn.word_frame hf hr.1,hr.2⟩
    · intro f hmem hsp hrequested
      exact havailable f (hmem.trans hf.slice_saved_memory) (hsp.trans hf.slice_saved_rsp) hrequested

/-- The exported compiled slice entry refines the unchanged Lean body for every
nonempty slice contained in the saved header, including its full array header. -/
theorem slice_legacy_header_entry (owned resources : BitVec 64 → Prop)
    (available : MachineData → Prop) (runtime : MachineState → Effects)
    (m : Mochi.Disk.Mmap) (i n : Nat) (d : MachineData)
    (wrapperBase coreBase entry stop : Int64) (map payload : UInt64)
    (ta tb tc tz aa ab ac az : UInt8) (w8 w16 w24 w32 w64 returnWord : Int)
    (hcWrapper : BytesAt d.dmem wrapperBase.toBitVec sliceEntryBytes)
    (hcTail : BytesAt d.dmem (wrapperBase+55).toBitVec [0xe9,ta,tb,tc,tz])
    (htTail : coreBase = wrapperBase+60+rel32Offset ta tb tc tz)
    (hcPrefix : BytesAt d.dmem coreBase.toBitVec sliceBodyPrefixBytes)
    (hcCall : BytesAt d.dmem (coreBase+53).toBitVec [0xe8,aa,ab,ac,az])
    (htCall : entry = coreBase+58+rel32Offset aa ab ac az)
    (hcHeader : BytesAt d.dmem (coreBase+58).toBitVec legacyHeaderBytes)
    (hcSetup : BytesAt d.dmem (coreBase+89).toBitVec sliceLegacySetupBytes)
    (hcLoop : BytesAt d.dmem (coreBase+128).toBitVec sliceCopyLoopBytes)
    (hcReturn : BytesAt d.dmem (coreBase+156).toBitVec sliceShortReturnBytes)
    (hprefixOwned : ∀ j, j < sliceBodyPrefixBytes.length → owned (coreBase.toBitVec+BitVec.ofNat 64 j))
    (hcallOwned : ∀ j, j < 5 → owned ((coreBase+53).toBitVec+BitVec.ofNat 64 j))
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((coreBase+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((coreBase+89).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((coreBase+128).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((coreBase+156).toBitVec+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (map.toBitVec+8#64+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < (m.slice i n).size → owned
      (map.toBitVec+BitVec.ofNat 64 (min i m.model.size+j)+16#64))
    (hsubset : ∀ p, owned p → resources p)
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      resources ((sliceSavedData d).regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsaveDisjoint : ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (hcallDisjoint : ∀ p, resources p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-64#64+BitVec.ofNat 64 j)
    (hsWrapper : ∀ pc : Nat, pc < 60 → wrapperBase+.ofNat pc ≠ stop)
    (hentryWrapper : ∀ pc : Nat, pc < 60 → wrapperBase+.ofNat pc ≠ entry)
    (hsCore : ∀ pc : Nat, pc < 170 → coreBase+.ofNat pc ≠ stop)
    (hentryCore : ∀ pc : Nat, pc < 170 → coreBase+.ofNat pc ≠ entry) (hsEntry : entry ≠ stop)
    (h8 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-32#64) 8 = some w32)
    (h64 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-64#64) 8 = some w64)
    (hreturnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8 = some returnWord)
    (hreturnValue : BitVec.ofInt 64 returnWord = stop.toBitVec) (halign : d.regs.rsp.toNat % 16 = 8)
    (hm : Represents m d map payload) (hi : NatArgument i d.regs.rsi) (hn : NatArgument n d.regs.rdx)
    (hheader : min i m.model.size+(m.slice i n).size ≤ 16) (hnonempty : 0 < (m.slice i n).size)
    (havailable : ∀ e : MachineData, e.dmem = (sliceSavedData d).dmem →
      e.regs.rsp = (sliceSavedData d).regs.rsp → e.regs.rdi.toNat = (m.slice i n).size+24 →
      available (nearCallData e (coreBase+58)))
    (hcontract : AllocContract resources available entry runtime) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop
      (fun t => ArrayReturn owned d (m.slice i n) t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some (m.slice i n).size)
      (60+8*(m.slice i n).size) ⟨d,wrapperBase⟩ := by
  apply runsWith_fuel_mono (n := (40+8*(m.slice i n).size)+20) (by omega)
  refine slice_entry_loaded (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime)
    d wrapperBase coreBase stop map ta tb tc tz (40+8*(m.slice i n).size) _ ?_ ?_ hcWrapper hcTail htTail hsWrapper
    hm.2.tag hm.2.mapPointer ?_
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,wrapperBase+.ofNat pc⟩ (hentryWrapper pc (by omega))]
    exact slice_entry_scalar e wrapperBase pc hp hbytes
  · intro e hbytes
    have hneq : wrapperBase+55 ≠ entry := by
      simpa only [show (.ofNat 55 : Int64)=55 by rfl] using hentryWrapper 55 (by decide)
    rw [runtimeEngine_code _ entry runtime ⟨e,wrapperBase+55⟩ hneq]
    exact slice_tail_scalar e (wrapperBase+55) ta tb tc tz hbytes
  · intro e hf hmap hstart hlen
    have hsizeNat : m.model.size.toUInt64.toNat = m.model.size := by
      have hbound := hm.1
      simp [Nat.toUInt64,Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
    have hmE : MapMemory e.dmem d.regs.rdi e.regs.rdi payload m.model.size.toUInt64
        (fun j => m.model[j.toNat]?.getD 0) := by
      rw [hf.memory,hmap]
      exact hm.2
    apply runsWith_post_mono (h := slice_legacy_header_helper owned resources available runtime m i n
      d.regs.rsi d.regs.rdx d.regs.rdi payload e coreBase entry stop m.model.size.toUInt64
      aa ab ac az w8 w16 w24 w32 w64 returnWord
      (by simpa only [hf.memory] using hcPrefix) (by simpa only [hf.memory] using hcCall) htCall
      (by simpa only [hf.memory] using hcHeader) (by simpa only [hf.memory] using hcSetup)
      (by simpa only [hf.memory] using hcLoop) (by simpa only [hf.memory] using hcReturn)
      hprefixOwned hcallOwned hheaderOwned hsetupOwned hloopOwned hreturnOwned
      (by simpa only [hmap] using hsizeOwned) (by simpa only [hmap] using hsourceOwned) hsubset
      (by simpa only [hf.slice_saved_rsp] using hstackOwned)
      (by simpa only [hf.stack] using hsaveDisjoint) (by simpa only [hf.stack] using hcallDisjoint)
      hsCore hentryCore hsEntry (by simpa only [hf.memory,hf.stack] using h8)
      (by simpa only [hf.memory,hf.stack] using h16) (by simpa only [hf.memory,hf.stack] using h24)
      (by simpa only [hf.memory,hf.stack] using h32) (by simpa only [hf.memory,hf.stack] using h64)
      (by simpa only [hf.memory,hf.stack] using hreturnWord) hreturnValue
      (by simpa only [hf.stack] using halign) hmE hsizeNat (by simpa only [hsizeNat] using hm.1)
      hi hn hstart hlen hheader hnonempty ?_ hcontract)
    · intro result hr
      exact ⟨ArrayReturn.word_frame hf hr.1,hr.2⟩
    · intro f hmem hsp hrequested
      exact havailable f (hmem.trans hf.slice_saved_memory) (hsp.trans hf.slice_saved_rsp) hrequested

end Mochi.Machine.Mmap
