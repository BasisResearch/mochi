import MochiMmap.HeaderCorrect
import MochiMmap.HeaderPayload
import MochiMmap.SliceSetupEngine
import MochiMmap.SliceCopyLoop
import MochiMmap.SliceEntryFrame
import MochiMmap.SavedStack
import MochiMmap.SliceReturnEngine

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The initialized fresh array receives the complete nonempty saved-header
slice and returns with its full scalar-array header and caller frame. -/
theorem slice_vex_header_copy_at (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (base stop : Int64) (start : Nat) (B : ByteArray)
    (hheaderCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] →
      BytesAt e.dmem (base+58).toBitVec vexHeaderBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩)
    (hsetupCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [90,93,95,98,103,106,117] →
      BytesAt e.dmem (base+90).toBitVec sliceVexSetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hloopCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [128,132,136,138,143,147,151,154] →
      BytesAt e.dmem (base+128).toBitVec sliceCopyLoopBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hreturnCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [156,160,163,164,165,167,169] →
      BytesAt e.dmem (base+156).toBitVec sliceShortReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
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
    (hfresh : ∀ p, owned p → ∀ j, j < B.size+24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hbound : start+B.size ≤ 16) (hnonempty : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hsize : B.size = d.regs.rbp.toNat)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hread : ∀ j, j < B.size → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hwrite : ∀ j, j < B.size → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rax.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some old)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size ∧ t.data.regs.rax = d.regs.rax ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+4#64) 2 =
          Mem.loadInt d.dmem (d.regs.rax.toBitVec+4#64) 2)
      (21+8*B.size) ⟨d,base+58⟩ := by
  let extended : BitVec 64 → Prop := fun p => owned p ∨ ∃ j, j < 24 ∧ p = d.regs.rax.toBitVec+BitVec.ofNat 64 j
  have hstartWord : d.regs.r12.toBitVec = BitVec.ofNat 64 start := by rw [←hstart]; simp
  have hnonzero : d.regs.rbp.toBitVec ≠ 0#64 := by
    intro hz
    have h := congrArg BitVec.toNat hz
    simp only [UInt64.toNat_toBitVec,BitVec.toNat_zero] at h
    omega
  apply runsWith_fuel_mono (n := ((7+8*B.size)+7)+7) (by omega)
  refine vex_header_continue execute owned d base stop ((7+8*B.size)+7) _ hheaderCode hcHeader hheaderOwned
    (fun p hp j hj => hfresh p hp j (by omega)) (fun pc hp => hs pc (by simp at hp; omega))
    oldCount oldTag oldWords hcount htag hwords ?_
  intro e hmem hregs _ _ hframe
  have hfields := initialized_header_layout d.dmem d.regs.rax d.regs.rbp.toBitVec B hsize
  dsimp only at hfields
  rw [←hmem] at hfields
  refine slice_vex_setup_nonempty execute e base stop (7+8*B.size) _ hsetupCode
    (bytesAt_frame hframe hsetupOwned hcSetup) (fun pc hp => hs pc (by simp at hp; omega))
    (by simpa only [hregs] using hnonzero) (by simpa only [hregs] using hcounter) ?_
  intro f hfmem _ hfregs
  have hframeF : ∀ p, owned p → f.dmem.get? p = d.dmem.get? p := by simpa only [hfmem] using hframe
  have hrcx : f.regs.rcx = d.regs.rax := by rw [hfregs,hregs]
  have hsp : f.regs.rsp = d.regs.rsp := by rw [hfregs,hregs]
  have h14 : f.regs.r14 = d.regs.r14 := by rw [hfregs,hregs]
  have h15 : f.regs.r15 = d.regs.r15 := by rw [hfregs,hregs]
  have hstackF := hstack.frame owned d f caller stop hsp h14 h15 hframeF hstackOwned
  have hsourceAddr (j : Nat) : f.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64 =
      d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64 := by
    simp only [hfregs,hregs,UInt64.toBitVec_add,hstartWord,BitVec.ofNat_add,BitVec.add_assoc]
  have hfieldsF := hfields
  rw [←hfmem] at hfieldsF
  have hclassF := initialized_header_runtime_meta d.dmem d.regs.rax.toBitVec d.regs.rbp.toBitVec
  dsimp only at hclassF
  rw [←hmem,←hfmem] at hclassF
  refine slice_copy_header_loop execute extended B.size f base stop start B.size 0 (fun j => B[j]?.getD 0) 7 _
    hloopCode (bytesAt_frame hframeF hloopOwned hcLoop)
    (fun j hj => Or.inl (hloopOwned j hj)) ?_ ?_
    (fun pc hp => hs pc (by simp at hp; omega)) hbound
    (by simpa only [hfregs,hregs] using hstart) (by simpa only [hfregs,hregs] using hsize.symm)
    (by rw [hfregs]; rfl) hnonempty (by omega) ?_ ?_ (by omega) ?_
  · intro j hj
    rw [hsourceAddr]
    exact Or.inl (hsourceOwned j hj)
  · intro p hp j hj
    rw [hrcx,payload_address_offset]
    rcases hp with hp | ⟨k,hk,rfl⟩
    · exact hfresh p hp (j+24) (by omega)
    · exact offset_address_ne d.regs.rax.toBitVec k (j+24) (by omega) (by omega) (by omega)
  · intro j hj
    rw [hsourceAddr]
    have hload := loadInt_frame (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 hframeF
      (fun index hi => by
        have hi0 : index = 0 := by omega
        subst index
        simpa only [BitVec.add_zero] using hsourceOwned j hj)
    exact hload.trans (hread j hj)
  · intro j hj
    rw [hrcx,hfmem,hmem,initialized_header_payload d.dmem d.regs.rax.toBitVec d.regs.rbp.toBitVec j (by omega)]
    exact hwrite j hj
  · intro g hcopy _ hcopied
    have hrcxG : g.regs.rcx = d.regs.rax :=
      (UInt64.toBitVec_inj.mp (hcopy.reg .rcx (by simp))).trans hrcx
    have hframeG : ∀ p, owned p → g.dmem.get? p = d.dmem.get? p := by
      intro p hp
      exact (hcopy.memory p (Or.inl hp)).trans (hframeF p hp)
    have hspG : g.regs.rsp = f.regs.rsp := UInt64.toBitVec_inj.mp (hcopy.reg .rsp (by simp))
    have h14G : g.regs.r14 = f.regs.r14 := UInt64.toBitVec_inj.mp (hcopy.reg .r14 (by simp))
    have h15G : g.regs.r15 = f.regs.r15 := UInt64.toBitVec_inj.mp (hcopy.reg .r15 (by simp))
    have hstackG := hstackF.frame owned f g caller stop hspG h14G h15G
      (fun p hp => hcopy.memory p (Or.inl hp)) (by simpa only [hsp] using hstackOwned)
    have hheaderLoad (offset width : Nat) (hfit : offset+width ≤ 24) :
        Mem.loadInt g.dmem (d.regs.rax.toBitVec+BitVec.ofNat 64 offset) width =
          Mem.loadInt f.dmem (d.regs.rax.toBitVec+BitVec.ofNat 64 offset) width := by
      apply loadInt_frame _ _ hcopy.memory
      intro j hj
      right
      refine ⟨offset+j,by omega,?_⟩
      rw [BitVec.ofNat_add,BitVec.add_assoc]
    have hmetaG : ByteArrayMeta g.dmem d.regs.rax B := by
      refine ⟨hfieldsF.1.sizeBound,?_,?_⟩
      · rw [hheaderLoad 7 1 (by decide)]
        exact hfieldsF.1.tag
      · rw [hheaderLoad 8 8 (by decide)]
        exact hfieldsF.1.size
    have harray : ByteArrayMemory g.dmem g.regs.rcx B := by
      rw [hrcxG]
      refine ⟨hmetaG,?_⟩
      intro index hi
      have h := hcopied index.toNat hi
      simpa only [hrcxG,BitVec.ofNat_toNat,BitVec.setWidth_eq] using h
    have hcountG : Mem.loadInt g.dmem d.regs.rax.toBitVec 4 = some 1 := by
      have h := hheaderLoad 0 4 (by decide)
      simp only [BitVec.add_zero] at h
      exact h.trans hfieldsF.2.1
    have hwidthG := (hheaderLoad 6 1 (by decide)).trans hfieldsF.2.2.1
    have hcapacityG := (hheaderLoad 16 8 (by decide)).trans hfieldsF.2.2.2
    have hclassG := (hheaderLoad 4 2 (by decide)).trans hclassF
    apply runsWith_post_mono (h := slice_short_returns execute g caller base stop hreturnCode
      (bytesAt_frame hframeG hreturnOwned hcReturn) (fun pc hp => hs pc (by simp at hp; omega)) hstackG)
    intro t ht
    refine ⟨ArrayReturn.of_result owned { caller with dmem := d.dmem } g.dmem g.zmms g.regs.rcx B t
      harray hframeG ht,?_,?_,?_,?_,?_⟩
    · simpa only [ht.1,ht.2.1,hrcxG] using hcountG
    · simpa only [ht.1,ht.2.1,hrcxG] using hwidthG
    · simpa only [ht.1,ht.2.1,hrcxG] using hcapacityG
    · exact ht.1.trans hrcxG
    · simpa only [ht.1,ht.2.1,hrcxG] using hclassG

/-- The original return statement follows from the full pointer/header result. -/
theorem slice_vex_header_copy_returns (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (base stop : Int64) (start : Nat) (B : ByteArray)
    (hheaderCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] →
      BytesAt e.dmem (base+58).toBitVec vexHeaderBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩)
    (hsetupCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [90,93,95,98,103,106,117] →
      BytesAt e.dmem (base+90).toBitVec sliceVexSetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hloopCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [128,132,136,138,143,147,151,154] →
      BytesAt e.dmem (base+128).toBitVec sliceCopyLoopBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hreturnCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [156,160,163,164,165,167,169] →
      BytesAt e.dmem (base+156).toBitVec sliceShortReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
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
    (hfresh : ∀ p, owned p → ∀ j, j < B.size+24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hbound : start+B.size ≤ 16) (hnonempty : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hsize : B.size = d.regs.rbp.toNat)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hread : ∀ j, j < B.size → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hwrite : ∀ j, j < B.size → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rax.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some old)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size)
      (21+8*B.size) ⟨d,base+58⟩ := by
  exact runsWith_post_mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩) (slice_vex_header_copy_at execute owned d caller base stop start B hheaderCode hsetupCode hloopCode hreturnCode
    hcHeader hcSetup hcLoop hcReturn hheaderOwned hsetupOwned hloopOwned hreturnOwned
    hstackOwned hsourceOwned hfresh hs hbound hnonempty hstart hsize hcounter
    oldCount oldTag oldWords hcount htag hwords hread hwrite hstack)

/-- The complete pointer, scalar-array header and caller frame are preserved. -/
theorem slice_legacy_header_copy_at (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (base stop : Int64) (start : Nat) (B : ByteArray)
    (hheaderCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] →
      BytesAt e.dmem (base+58).toBitVec legacyHeaderBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩)
    (hsetupCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [89,92,94,97,102,106,117] →
      BytesAt e.dmem (base+89).toBitVec sliceLegacySetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hloopCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [128,132,136,138,143,147,151,154] →
      BytesAt e.dmem (base+128).toBitVec sliceCopyLoopBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hreturnCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [156,160,163,164,165,167,169] →
      BytesAt e.dmem (base+156).toBitVec sliceShortReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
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
    (hfresh : ∀ p, owned p → ∀ j, j < B.size+24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hbound : start+B.size ≤ 16) (hnonempty : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hsize : B.size = d.regs.rbp.toNat)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hread : ∀ j, j < B.size → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hwrite : ∀ j, j < B.size → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rax.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some old)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size ∧ t.data.regs.rax = d.regs.rax ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+4#64) 2 =
          Mem.loadInt d.dmem (d.regs.rax.toBitVec+4#64) 2)
      (21+8*B.size) ⟨d,base+58⟩ := by
  let extended : BitVec 64 → Prop := fun p => owned p ∨ ∃ j, j < 24 ∧ p = d.regs.rax.toBitVec+BitVec.ofNat 64 j
  have hstartWord : d.regs.r12.toBitVec = BitVec.ofNat 64 start := by rw [←hstart]; simp
  have hnonzero : d.regs.rbp.toBitVec ≠ 0#64 := by
    intro hz
    have h := congrArg BitVec.toNat hz
    simp only [UInt64.toNat_toBitVec,BitVec.toNat_zero] at h
    omega
  apply runsWith_fuel_mono (n := ((7+8*B.size)+7)+7) (by omega)
  refine legacy_header_continue execute owned d base stop ((7+8*B.size)+7) _ hheaderCode hcHeader hheaderOwned
    (fun p hp j hj => hfresh p hp j (by omega)) (fun pc hp => hs pc (by simp at hp; omega))
    oldCount oldTag oldWords hcount htag hwords ?_
  intro e hmem hregs _ _ hframe
  have hfields := initialized_header_layout d.dmem d.regs.rax d.regs.rbp.toBitVec B hsize
  dsimp only at hfields
  rw [←hmem] at hfields
  refine slice_legacy_setup_nonempty execute e base stop (7+8*B.size) _ hsetupCode
    (bytesAt_frame hframe hsetupOwned hcSetup) (fun pc hp => hs pc (by simp at hp; omega))
    (by simpa only [hregs] using hnonzero) (by simpa only [hregs] using hcounter) ?_
  intro f hfmem _ hfregs
  have hframeF : ∀ p, owned p → f.dmem.get? p = d.dmem.get? p := by simpa only [hfmem] using hframe
  have hrcx : f.regs.rcx = d.regs.rax := by rw [hfregs,hregs]
  have hsp : f.regs.rsp = d.regs.rsp := by rw [hfregs,hregs]
  have h14 : f.regs.r14 = d.regs.r14 := by rw [hfregs,hregs]
  have h15 : f.regs.r15 = d.regs.r15 := by rw [hfregs,hregs]
  have hstackF := hstack.frame owned d f caller stop hsp h14 h15 hframeF hstackOwned
  have hsourceAddr (j : Nat) : f.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64 =
      d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64 := by
    simp only [hfregs,hregs,UInt64.toBitVec_add,hstartWord,BitVec.ofNat_add,BitVec.add_assoc]
  have hfieldsF := hfields
  rw [←hfmem] at hfieldsF
  have hclassF := initialized_header_runtime_meta d.dmem d.regs.rax.toBitVec d.regs.rbp.toBitVec
  dsimp only at hclassF
  rw [←hmem,←hfmem] at hclassF
  refine slice_copy_header_loop execute extended B.size f base stop start B.size 0 (fun j => B[j]?.getD 0) 7 _
    hloopCode (bytesAt_frame hframeF hloopOwned hcLoop)
    (fun j hj => Or.inl (hloopOwned j hj)) ?_ ?_
    (fun pc hp => hs pc (by simp at hp; omega)) hbound
    (by simpa only [hfregs,hregs] using hstart) (by simpa only [hfregs,hregs] using hsize.symm)
    (by rw [hfregs]; rfl) hnonempty (by omega) ?_ ?_ (by omega) ?_
  · intro j hj
    rw [hsourceAddr]
    exact Or.inl (hsourceOwned j hj)
  · intro p hp j hj
    rw [hrcx,payload_address_offset]
    rcases hp with hp | ⟨k,hk,rfl⟩
    · exact hfresh p hp (j+24) (by omega)
    · exact offset_address_ne d.regs.rax.toBitVec k (j+24) (by omega) (by omega) (by omega)
  · intro j hj
    rw [hsourceAddr]
    have hload := loadInt_frame (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 hframeF
      (fun index hi => by
        have hi0 : index = 0 := by omega
        subst index
        simpa only [BitVec.add_zero] using hsourceOwned j hj)
    exact hload.trans (hread j hj)
  · intro j hj
    rw [hrcx,hfmem,hmem,initialized_header_payload d.dmem d.regs.rax.toBitVec d.regs.rbp.toBitVec j (by omega)]
    exact hwrite j hj
  · intro g hcopy _ hcopied
    have hrcxG : g.regs.rcx = d.regs.rax :=
      (UInt64.toBitVec_inj.mp (hcopy.reg .rcx (by simp))).trans hrcx
    have hframeG : ∀ p, owned p → g.dmem.get? p = d.dmem.get? p := by
      intro p hp
      exact (hcopy.memory p (Or.inl hp)).trans (hframeF p hp)
    have hspG : g.regs.rsp = f.regs.rsp := UInt64.toBitVec_inj.mp (hcopy.reg .rsp (by simp))
    have h14G : g.regs.r14 = f.regs.r14 := UInt64.toBitVec_inj.mp (hcopy.reg .r14 (by simp))
    have h15G : g.regs.r15 = f.regs.r15 := UInt64.toBitVec_inj.mp (hcopy.reg .r15 (by simp))
    have hstackG := hstackF.frame owned f g caller stop hspG h14G h15G
      (fun p hp => hcopy.memory p (Or.inl hp)) (by simpa only [hsp] using hstackOwned)
    have hheaderLoad (offset width : Nat) (hfit : offset+width ≤ 24) :
        Mem.loadInt g.dmem (d.regs.rax.toBitVec+BitVec.ofNat 64 offset) width =
          Mem.loadInt f.dmem (d.regs.rax.toBitVec+BitVec.ofNat 64 offset) width := by
      apply loadInt_frame _ _ hcopy.memory
      intro j hj
      right
      refine ⟨offset+j,by omega,?_⟩
      rw [BitVec.ofNat_add,BitVec.add_assoc]
    have hmetaG : ByteArrayMeta g.dmem d.regs.rax B := by
      refine ⟨hfieldsF.1.sizeBound,?_,?_⟩
      · rw [hheaderLoad 7 1 (by decide)]
        exact hfieldsF.1.tag
      · rw [hheaderLoad 8 8 (by decide)]
        exact hfieldsF.1.size
    have harray : ByteArrayMemory g.dmem g.regs.rcx B := by
      rw [hrcxG]
      refine ⟨hmetaG,?_⟩
      intro index hi
      have h := hcopied index.toNat hi
      simpa only [hrcxG,BitVec.ofNat_toNat,BitVec.setWidth_eq] using h
    have hcountG : Mem.loadInt g.dmem d.regs.rax.toBitVec 4 = some 1 := by
      have h := hheaderLoad 0 4 (by decide)
      simp only [BitVec.add_zero] at h
      exact h.trans hfieldsF.2.1
    have hwidthG := (hheaderLoad 6 1 (by decide)).trans hfieldsF.2.2.1
    have hcapacityG := (hheaderLoad 16 8 (by decide)).trans hfieldsF.2.2.2
    have hclassG := (hheaderLoad 4 2 (by decide)).trans hclassF
    apply runsWith_post_mono (h := slice_short_returns execute g caller base stop hreturnCode
      (bytesAt_frame hframeG hreturnOwned hcReturn) (fun pc hp => hs pc (by simp at hp; omega)) hstackG)
    intro t ht
    refine ⟨ArrayReturn.of_result owned { caller with dmem := d.dmem } g.dmem g.zmms g.regs.rcx B t
      harray hframeG ht,?_,?_,?_,?_,?_⟩
    · simpa only [ht.1,ht.2.1,hrcxG] using hcountG
    · simpa only [ht.1,ht.2.1,hrcxG] using hwidthG
    · simpa only [ht.1,ht.2.1,hrcxG] using hcapacityG
    · exact ht.1.trans hrcxG
    · simpa only [ht.1,ht.2.1,hrcxG] using hclassG

/-- The original return statement follows from the full pointer/header result. -/
theorem slice_legacy_header_copy_returns (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (base stop : Int64) (start : Nat) (B : ByteArray)
    (hheaderCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] →
      BytesAt e.dmem (base+58).toBitVec legacyHeaderBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩)
    (hsetupCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [89,92,94,97,102,106,117] →
      BytesAt e.dmem (base+89).toBitVec sliceLegacySetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hloopCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [128,132,136,138,143,147,151,154] →
      BytesAt e.dmem (base+128).toBitVec sliceCopyLoopBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hreturnCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [156,160,163,164,165,167,169] →
      BytesAt e.dmem (base+156).toBitVec sliceShortReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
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
    (hfresh : ∀ p, owned p → ∀ j, j < B.size+24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hbound : start+B.size ≤ 16) (hnonempty : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hsize : B.size = d.regs.rbp.toNat)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hread : ∀ j, j < B.size → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hwrite : ∀ j, j < B.size → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rax.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some old)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size)
      (21+8*B.size) ⟨d,base+58⟩ := by
  exact runsWith_post_mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩) (slice_legacy_header_copy_at execute owned d caller base stop start B hheaderCode hsetupCode hloopCode hreturnCode
    hcHeader hcSetup hcLoop hcReturn hheaderOwned hsetupOwned hloopOwned hreturnOwned
    hstackOwned hsourceOwned hfresh hs hbound hnonempty hstart hsize hcounter
    oldCount oldTag oldWords hcount htag hwords hread hwrite hstack)

end Mochi.Machine.Mmap
