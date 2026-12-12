import MochiMmap.SliceAlloc
import MochiMmap.AllocSlots
import MochiMmap.SliceHeaderCopyCorrect

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Allocation and the complete saved-header copy path return the exact array
with its initialized scalar-array header and the original caller frame. -/
theorem slice_vex_alloc_header_copy (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d caller : MachineData) (base entry stop : Int64)
    (start : Nat) (B : ByteArray) (a b c z : UInt8) (oldCallSlot : Int)
    (hcCall : BytesAt d.dmem (base+53).toBitVec [0xe8,a,b,c,z])
    (ht : entry = base+58+rel32Offset a b c z)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec vexHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hcLoop : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((base+90).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < B.size → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64))
    (hcallDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hentryOutside : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ entry) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCallSlot)
    (havailable : available (nearCallData d (base+58)))
    (halign : (nearCallData d (base+58)).regs.rsp.toNat % 16 = 8)
    (hcontract : AllocContract owned available entry runtime)
    (hbound : start+B.size ≤ 16) (hnonempty : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hsize : B.size = d.regs.rbp.toNat)
    (hrequested : d.regs.rdi.toNat = B.size+24) (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (hread : ∀ j, j < B.size → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hstack : SliceReturnStack d caller stop) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size)
      (23+8*B.size) ⟨d,base+53⟩ := by
  have hcallFrame := nearCallData_memory owned d (base+58) hcallDisjoint
  apply runsWith_fuel_mono (n := (21+8*B.size)+2) (by omega)
  refine slice_alloc_continue owned available runtime d base entry stop a b c z oldCallSlot (21+8*B.size) _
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
  have h13G : g.regs.r13 = d.regs.r13 := halloc.r13
  have h12G : g.regs.r12 = d.regs.r12 := halloc.r12
  have hbpG : g.regs.rbp = d.regs.rbp := halloc.rbp
  have hbxG : g.regs.rbx = d.regs.rbx := halloc.rbx
  have hrequestedG : (nearCallData d (base+58)).regs.rdi.toNat = B.size+24 := hrequested
  have hsizeG : 24 ≤ (nearCallData d (base+58)).regs.rdi.toNat := by rw [hrequestedG]; omega
  obtain ⟨⟨oldCount,hcount⟩,⟨oldTag,htag⟩,⟨oldWords,hwords⟩⟩ := halloc.header_slots hsizeG
  have hreadG (j : Nat) (hj : j < B.size) : Mem.loadInt g.dmem
      (g.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat := by
    have hr13 : g.regs.r13 = d.regs.r13 := halloc.r13
    rw [hr13]
    have hload := loadInt_frame (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 hframe
      (fun index hi => by
        have hi0 : index = 0 := by omega
        subst index
        simpa only [BitVec.add_zero] using hsourceOwned j hj)
    exact hload.trans (hread j hj)
  have hwriteG (j : Nat) (hj : j < B.size) : ∃ word : Int,
      Mem.loadInt g.dmem (g.regs.rax.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some word := by
    rw [payload_address_offset]
    exact halloc.storage (j+24) 1 (by rw [hrequestedG]; omega)
  apply runsWith_post_mono (h := slice_vex_header_copy_returns
    (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) owned g caller base stop start B
    ?_ ?_ ?_ ?_ (bytesAt_frame hframe hheaderOwned hcHeader) (bytesAt_frame hframe hsetupOwned hcSetup)
    (bytesAt_frame hframe hloopOwned hcLoop) (bytesAt_frame hframe hreturnOwned hcReturn)
    hheaderOwned hsetupOwned hloopOwned hreturnOwned (by simpa only [hsp] using hstackOwned)
    (by simpa only [h13G] using hsourceOwned)
    (fun p hp j hj => halloc.fresh p hp j (by rw [hrequestedG]; exact hj)) hs hbound hnonempty
    (by simpa only [h12G] using hstart) (by simpa only [hbpG] using hsize)
    (by simpa only [hbxG] using hcounter) oldCount oldTag oldWords hcount htag hwords
    hreadG hwriteG hstackG)
  · intro result hr
    exact ⟨ArrayReturn.rebase (caller := { caller with dmem := d.dmem })
      (before := g.dmem) hr.1 (fun _ hp => hp) hframe,hr.2⟩
  · intro e pc hp _
    apply runtimeEngine_code
    exact hentryOutside pc (by simp at hp; omega)
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩ (hentryOutside pc (by simp at hp; omega))]
    exact slice_vex_setup_scalar e base pc hp hbytes
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩ (hentryOutside pc (by simp at hp; omega))]
    exact slice_copy_scalar e base pc (by simp at hp; omega) (by simp at hp; omega) hbytes
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩ (hentryOutside pc (by simp at hp; omega))]
    exact slice_short_return_scalar e base pc hp hbytes

/-- Allocation and the complete saved-header copy path return the exact array
with its initialized scalar-array header and the original caller frame. -/
theorem slice_legacy_alloc_header_copy (owned : BitVec 64 → Prop) (available : MachineData → Prop)
    (runtime : MachineState → Effects) (d caller : MachineData) (base entry stop : Int64)
    (start : Nat) (B : ByteArray) (a b c z : UInt8) (oldCallSlot : Int)
    (hcCall : BytesAt d.dmem (base+53).toBitVec [0xe8,a,b,c,z])
    (ht : entry = base+58+rel32Offset a b c z)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec legacyHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hcLoop : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((base+89).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < B.size → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64))
    (hcallDisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hentryOutside : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ entry) (hsEntry : entry ≠ stop)
    (hslot : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some oldCallSlot)
    (havailable : available (nearCallData d (base+58)))
    (halign : (nearCallData d (base+58)).regs.rsp.toNat % 16 = 8)
    (hcontract : AllocContract owned available entry runtime)
    (hbound : start+B.size ≤ 16) (hnonempty : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hsize : B.size = d.regs.rbp.toNat)
    (hrequested : d.regs.rdi.toNat = B.size+24) (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (hread : ∀ j, j < B.size → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hstack : SliceReturnStack d caller stop) :
    runsWith (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size)
      (23+8*B.size) ⟨d,base+53⟩ := by
  have hcallFrame := nearCallData_memory owned d (base+58) hcallDisjoint
  apply runsWith_fuel_mono (n := (21+8*B.size)+2) (by omega)
  refine slice_alloc_continue owned available runtime d base entry stop a b c z oldCallSlot (21+8*B.size) _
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
  have h13G : g.regs.r13 = d.regs.r13 := halloc.r13
  have h12G : g.regs.r12 = d.regs.r12 := halloc.r12
  have hbpG : g.regs.rbp = d.regs.rbp := halloc.rbp
  have hbxG : g.regs.rbx = d.regs.rbx := halloc.rbx
  have hrequestedG : (nearCallData d (base+58)).regs.rdi.toNat = B.size+24 := hrequested
  have hsizeG : 24 ≤ (nearCallData d (base+58)).regs.rdi.toNat := by rw [hrequestedG]; omega
  obtain ⟨⟨oldCount,hcount⟩,⟨oldTag,htag⟩,⟨oldWords,hwords⟩⟩ := halloc.header_slots hsizeG
  have hreadG (j : Nat) (hj : j < B.size) : Mem.loadInt g.dmem
      (g.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat := by
    have hr13 : g.regs.r13 = d.regs.r13 := halloc.r13
    rw [hr13]
    have hload := loadInt_frame (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 hframe
      (fun index hi => by
        have hi0 : index = 0 := by omega
        subst index
        simpa only [BitVec.add_zero] using hsourceOwned j hj)
    exact hload.trans (hread j hj)
  have hwriteG (j : Nat) (hj : j < B.size) : ∃ word : Int,
      Mem.loadInt g.dmem (g.regs.rax.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some word := by
    rw [payload_address_offset]
    exact halloc.storage (j+24) 1 (by rw [hrequestedG]; omega)
  apply runsWith_post_mono (h := slice_legacy_header_copy_returns
    (runtimeEngine (stepLegacyVectorUsing fetchF) entry runtime) owned g caller base stop start B
    ?_ ?_ ?_ ?_ (bytesAt_frame hframe hheaderOwned hcHeader) (bytesAt_frame hframe hsetupOwned hcSetup)
    (bytesAt_frame hframe hloopOwned hcLoop) (bytesAt_frame hframe hreturnOwned hcReturn)
    hheaderOwned hsetupOwned hloopOwned hreturnOwned (by simpa only [hsp] using hstackOwned)
    (by simpa only [h13G] using hsourceOwned)
    (fun p hp j hj => halloc.fresh p hp j (by rw [hrequestedG]; exact hj)) hs hbound hnonempty
    (by simpa only [h12G] using hstart) (by simpa only [hbpG] using hsize)
    (by simpa only [hbxG] using hcounter) oldCount oldTag oldWords hcount htag hwords
    hreadG hwriteG hstackG)
  · intro result hr
    exact ⟨ArrayReturn.rebase (caller := { caller with dmem := d.dmem })
      (before := g.dmem) hr.1 (fun _ hp => hp) hframe,hr.2⟩
  · intro e pc hp _
    apply runtimeEngine_code
    exact hentryOutside pc (by simp at hp; omega)
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩ (hentryOutside pc (by simp at hp; omega))]
    exact slice_legacy_setup_scalar e base pc hp hbytes
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩ (hentryOutside pc (by simp at hp; omega))]
    exact slice_copy_scalar e base pc (by simp at hp; omega) (by simp at hp; omega) hbytes
  · intro e pc hp hbytes
    rw [runtimeEngine_code _ entry runtime ⟨e,base+.ofNat pc⟩ (hentryOutside pc (by simp at hp; omega))]
    exact slice_short_return_scalar e base pc hp hbytes

end Mochi.Machine.Mmap
