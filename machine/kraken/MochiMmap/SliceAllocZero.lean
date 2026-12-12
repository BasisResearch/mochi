import MochiMmap.SliceAlloc
import MochiMmap.AllocSlots
import MochiMmap.SliceZero
import MochiMmap.SliceReturnEngine
import MochiMmap.Spec

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The real allocator CALL, supplied allocation summary and complete empty
return path produce the original empty Lean slice with its caller frame. -/
theorem slice_vex_alloc_zero (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (m : Mochi.Disk.Mmap) (i n : Nat)
    (d caller : MachineData) (base entry stop : Int64)
    (a b c f : UInt8) (oldCallSlot : Int)
    (hcCall : BytesAt d.dmem (base+53).toBitVec [0xe8,a,b,c,f])
    (ht : entry = base+58+rel32Offset a b c f)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec vexHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((base+90).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hcallDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hentryOutside : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ entry)
    (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCallSlot)
    (havailable : available (nearCallData d (base+58)))
    (halign : (nearCallData d (base+58)).regs.rsp.toNat % 16 = 8)
    (hcontract : AllocContract owned available entry runtime)
    (hzero : d.regs.rbp.toBitVec = 0#64) (hsize : d.regs.rdi.toNat = 24)
    (hslice : m.slice i n = ByteArray.empty)
    (hstack : SliceReturnStack d caller stop) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop
      (ArrayReturn owned { caller with dmem := d.dmem } (m.slice i n)) 18 ⟨d,base+53⟩ := by
  rw [hslice]
  have hcallFrame := nearCallData_memory owned d (base+58) hcallDisjoint
  refine slice_alloc_continue owned available runtime d base entry stop a b c f oldCallSlot 16 _
    hcCall ht (by simpa only [show (.ofNat 53 : Int64)=53 by rfl] using hentryOutside 53 (by decide))
    (by simpa only [show (.ofNat 53 : Int64)=53 by rfl] using hs 53 (by decide))
    hsEntry hslot havailable halign hcontract ?_
  intro t hpc halloc
  rcases t with ⟨g,pc⟩
  dsimp only at hpc
  subst pc
  have hframe : ∀ p, owned p → g.dmem.get? p = d.dmem.get? p := by
    intro p hp
    exact (halloc.memory p hp).trans (hcallFrame p hp)
  have hsp : g.regs.rsp = d.regs.rsp := by
    apply UInt64.toBitVec_inj.mp
    have h := halloc.stack
    change g.regs.rsp.toBitVec = (d.regs.rsp-8).toBitVec+8#64 at h
    rw [UInt64.toBitVec_sub] at h
    change g.regs.rsp.toBitVec = d.regs.rsp.toBitVec-8#64+8#64 at h
    simpa only [BitVec.sub_add_cancel] using h
  have hstackG := hstack.frame owned d g caller stop hsp halloc.r14 halloc.r15 hframe hstackOwned
  have hsizeG : 24 ≤ (nearCallData d (base+58)).regs.rdi.toNat := by
    change 24 ≤ d.regs.rdi.toNat
    omega
  obtain ⟨⟨oldCount,hcount⟩,⟨oldTag,htag⟩,⟨oldWords,hwords⟩⟩ := halloc.header_slots hsizeG
  have hzeroG : g.regs.rbp.toBitVec = 0#64 := by
    have hbp : g.regs.rbp = d.regs.rbp := halloc.rbp
    rw [hbp,hzero]
  apply runsWith_post_mono (h := slice_vex_zero_returns
    (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) owned g caller base stop
    ?_ ?_ ?_ (bytesAt_frame hframe hheaderOwned hcHeader) (bytesAt_frame hframe hsetupOwned hcSetup)
    (bytesAt_frame hframe hreturnOwned hcReturn) hheaderOwned hsetupOwned hreturnOwned
    (by simpa only [hsp] using hstackOwned) (halloc.fresh_header hsizeG) hs hzeroG
    oldCount oldTag oldWords hcount htag hwords hstackG)
  · intro result hr
    exact ArrayReturn.rebase (caller := { caller with dmem := d.dmem })
      (before := g.dmem) hr (fun _ hp => hp) hframe
  · intro e pc hp _
    apply runtimeEngine_code
    exact hentryOutside pc (by simp at hp; omega)
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩
      (hentryOutside pc (by simp at hp; omega))]
    exact slice_vex_setup_scalar e base pc hp hbytes
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩
      (hentryOutside pc (by simp at hp; omega))]
    exact slice_short_return_scalar e base pc hp hbytes

/-- The real allocator CALL, supplied allocation summary and complete empty
return path produce the original empty Lean slice with its caller frame. -/
theorem slice_legacy_alloc_zero (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (m : Mochi.Disk.Mmap) (i n : Nat)
    (d caller : MachineData) (base entry stop : Int64)
    (a b c f : UInt8) (oldCallSlot : Int)
    (hcCall : BytesAt d.dmem (base+53).toBitVec [0xe8,a,b,c,f])
    (ht : entry = base+58+rel32Offset a b c f)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec legacyHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((base+89).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hcallDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hentryOutside : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ entry)
    (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCallSlot)
    (havailable : available (nearCallData d (base+58)))
    (halign : (nearCallData d (base+58)).regs.rsp.toNat % 16 = 8)
    (hcontract : AllocContract owned available entry runtime)
    (hzero : d.regs.rbp.toBitVec = 0#64) (hsize : d.regs.rdi.toNat = 24)
    (hslice : m.slice i n = ByteArray.empty)
    (hstack : SliceReturnStack d caller stop) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop
      (ArrayReturn owned { caller with dmem := d.dmem } (m.slice i n)) 18 ⟨d,base+53⟩ := by
  rw [hslice]
  have hcallFrame := nearCallData_memory owned d (base+58) hcallDisjoint
  refine slice_alloc_continue owned available runtime d base entry stop a b c f oldCallSlot 16 _
    hcCall ht (by simpa only [show (.ofNat 53 : Int64)=53 by rfl] using hentryOutside 53 (by decide))
    (by simpa only [show (.ofNat 53 : Int64)=53 by rfl] using hs 53 (by decide))
    hsEntry hslot havailable halign hcontract ?_
  intro t hpc halloc
  rcases t with ⟨g,pc⟩
  dsimp only at hpc
  subst pc
  have hframe : ∀ p, owned p → g.dmem.get? p = d.dmem.get? p := by
    intro p hp
    exact (halloc.memory p hp).trans (hcallFrame p hp)
  have hsp : g.regs.rsp = d.regs.rsp := by
    apply UInt64.toBitVec_inj.mp
    have h := halloc.stack
    change g.regs.rsp.toBitVec = (d.regs.rsp-8).toBitVec+8#64 at h
    rw [UInt64.toBitVec_sub] at h
    change g.regs.rsp.toBitVec = d.regs.rsp.toBitVec-8#64+8#64 at h
    simpa only [BitVec.sub_add_cancel] using h
  have hstackG := hstack.frame owned d g caller stop hsp halloc.r14 halloc.r15 hframe hstackOwned
  have hsizeG : 24 ≤ (nearCallData d (base+58)).regs.rdi.toNat := by
    change 24 ≤ d.regs.rdi.toNat
    omega
  obtain ⟨⟨oldCount,hcount⟩,⟨oldTag,htag⟩,⟨oldWords,hwords⟩⟩ := halloc.header_slots hsizeG
  have hzeroG : g.regs.rbp.toBitVec = 0#64 := by
    have hbp : g.regs.rbp = d.regs.rbp := halloc.rbp
    rw [hbp,hzero]
  apply runsWith_post_mono (h := slice_legacy_zero_returns
    (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) owned g caller base stop
    ?_ ?_ ?_ (bytesAt_frame hframe hheaderOwned hcHeader) (bytesAt_frame hframe hsetupOwned hcSetup)
    (bytesAt_frame hframe hreturnOwned hcReturn) hheaderOwned hsetupOwned hreturnOwned
    (by simpa only [hsp] using hstackOwned) (halloc.fresh_header hsizeG) hs hzeroG
    oldCount oldTag oldWords hcount htag hwords hstackG)
  · intro result hr
    exact ArrayReturn.rebase (caller := { caller with dmem := d.dmem })
      (before := g.dmem) hr (fun _ hp => hp) hframe
  · intro e pc hp _
    apply runtimeEngine_code
    exact hentryOutside pc (by simp at hp; omega)
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩
      (hentryOutside pc (by simp at hp; omega))]
    exact slice_legacy_setup_scalar e base pc hp hbytes
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩
      (hentryOutside pc (by simp at hp; omega))]
    exact slice_short_return_scalar e base pc hp hbytes

end Mochi.Machine.Mmap
