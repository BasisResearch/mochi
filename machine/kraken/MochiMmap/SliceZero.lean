import MochiMmap.HeaderPayload
import MochiMmap.HeaderCorrect
import MochiMmap.SliceSetupEngine
import MochiMmap.SavedStack
import MochiMmap.ArrayReturn

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A zero-length fresh allocation is initialized and returned as the exact
empty Lean ByteArray, restoring the caller frame in sixteen actual steps. -/
theorem slice_vex_zero_at (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (base stop : Int64)
    (hheaderCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] →
      BytesAt e.dmem (base+58).toBitVec vexHeaderBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩)
    (hsetupCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [90,93,95,98,103,106,117] →
      BytesAt e.dmem (base+90).toBitVec sliceVexSetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hreturnCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [156,160,163,164,165,167,169] →
      BytesAt e.dmem (base+156).toBitVec sliceShortReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec vexHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((base+90).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hzero : d.regs.rbp.toBitVec = 0#64)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop (fun t => ArrayReturn owned { caller with dmem := d.dmem } ByteArray.empty t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some 0 ∧
        t.data.regs.rax = d.regs.rax ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+4#64) 2 =
          Mem.loadInt d.dmem (d.regs.rax.toBitVec+4#64) 2)
      16 ⟨d,base+58⟩ := by
  refine vex_header_continue execute owned d base stop 9 _ hheaderCode hcHeader hheaderOwned
    hdisjoint (fun pc hp => hs pc (by simp at hp; omega))
    oldCount oldTag oldWords hcount htag hwords ?_
  intro e hmem hregs _ _ hframe
  have hsp : e.regs.rsp = d.regs.rsp := by rw [hregs]
  have h14 : e.regs.r14 = d.regs.r14 := by rw [hregs]
  have h15 : e.regs.r15 = d.regs.r15 := by rw [hregs]
  have hstackE := hstack.frame owned d e caller stop hsp h14 h15 hframe hstackOwned
  have hsize : ByteArray.empty.size = d.regs.rbp.toBitVec.toNat := by rw [hzero]; rfl
  have hfields := initialized_header_layout d.dmem d.regs.rax d.regs.rbp.toBitVec ByteArray.empty hsize
  dsimp only at hfields
  rw [←hmem] at hfields
  have hmeta := hfields.1
  have hclass := initialized_header_runtime_meta d.dmem d.regs.rax.toBitVec d.regs.rbp.toBitVec
  dsimp only at hclass
  rw [←hmem] at hclass
  have harray : ByteArrayMemory e.dmem d.regs.rax ByteArray.empty := by
    refine ⟨hmeta,?_⟩
    intro i hi
    simp at hi
  have hrcx : e.regs.rcx = d.regs.rax := by rw [hregs]
  have hzeroE : e.regs.rbp.toBitVec = 0#64 := by simpa only [hregs] using hzero
  refine slice_vex_setup_empty execute e base stop 7 _ hsetupCode
    (bytesAt_frame hframe hsetupOwned hcSetup)
    (fun pc hp => hs pc (by simp at hp; omega)) hzeroE ?_
  intro f hfmem _ hfregs
  have hframeF : ∀ p, owned p → f.dmem.get? p = d.dmem.get? p := by
    simpa only [hfmem] using hframe
  have hstackF := hstackE.frame owned e f caller stop
    (by rw [hfregs]) (by rw [hfregs]) (by rw [hfregs])
    (fun p _ => congrArg (fun mem : DataMem => mem.get? p) hfmem)
    (by simpa only [hsp] using hstackOwned)
  apply runsWith_post_mono (h := slice_short_returns execute f caller base stop hreturnCode
    (bytesAt_frame hframeF hreturnOwned hcReturn)
    (fun pc hp => hs pc (by simp at hp; omega)) hstackF)
  intro t ht
  have hpointer : t.data.regs.rax = d.regs.rax := by
    rw [ht.1,hfregs,hrcx]
  have hmemory : t.data.dmem = e.dmem := ht.2.1.trans hfmem
  refine ⟨ArrayReturn.of_result owned { caller with dmem := d.dmem } f.dmem f.zmms f.regs.rcx ByteArray.empty t
    ?_ hframeF ht,?_,?_,?_,hpointer,?_⟩
  · simpa only [hfmem,hfregs,hrcx] using harray
  · simpa only [hpointer,hmemory] using hfields.2.1
  · simpa only [hpointer,hmemory] using hfields.2.2.1
  · simpa [hpointer,hmemory] using hfields.2.2.2
  · simpa only [hpointer,hmemory] using hclass

/-- The original return statement follows from the full pointer/header result. -/
theorem slice_vex_zero_returns (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (base stop : Int64)
    (hheaderCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] →
      BytesAt e.dmem (base+58).toBitVec vexHeaderBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩)
    (hsetupCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [90,93,95,98,103,106,117] →
      BytesAt e.dmem (base+90).toBitVec sliceVexSetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hreturnCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [156,160,163,164,165,167,169] →
      BytesAt e.dmem (base+156).toBitVec sliceShortReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec vexHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((base+90).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hzero : d.regs.rbp.toBitVec = 0#64)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop (ArrayReturn owned { caller with dmem := d.dmem } ByteArray.empty)
      16 ⟨d,base+58⟩ := by
  exact runsWith_post_mono (fun _ h => h.1) (slice_vex_zero_at execute owned d caller base stop hheaderCode hsetupCode hreturnCode
    hcHeader hcSetup hcReturn hheaderOwned hsetupOwned hreturnOwned hstackOwned hdisjoint hs hzero
    oldCount oldTag oldWords hcount htag hwords hstack)

/-- The complete pointer, scalar-array header and caller frame are preserved. -/
theorem slice_legacy_zero_at (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (base stop : Int64)
    (hheaderCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] →
      BytesAt e.dmem (base+58).toBitVec legacyHeaderBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩)
    (hsetupCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [89,92,94,97,102,106,117] →
      BytesAt e.dmem (base+89).toBitVec sliceLegacySetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hreturnCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [156,160,163,164,165,167,169] →
      BytesAt e.dmem (base+156).toBitVec sliceShortReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec legacyHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((base+89).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hzero : d.regs.rbp.toBitVec = 0#64)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop (fun t => ArrayReturn owned { caller with dmem := d.dmem } ByteArray.empty t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some 0 ∧
        t.data.regs.rax = d.regs.rax ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+4#64) 2 =
          Mem.loadInt d.dmem (d.regs.rax.toBitVec+4#64) 2)
      16 ⟨d,base+58⟩ := by
  refine legacy_header_continue execute owned d base stop 9 _ hheaderCode hcHeader hheaderOwned
    hdisjoint (fun pc hp => hs pc (by simp at hp; omega))
    oldCount oldTag oldWords hcount htag hwords ?_
  intro e hmem hregs _ _ hframe
  have hsp : e.regs.rsp = d.regs.rsp := by rw [hregs]
  have h14 : e.regs.r14 = d.regs.r14 := by rw [hregs]
  have h15 : e.regs.r15 = d.regs.r15 := by rw [hregs]
  have hstackE := hstack.frame owned d e caller stop hsp h14 h15 hframe hstackOwned
  have hsize : ByteArray.empty.size = d.regs.rbp.toBitVec.toNat := by rw [hzero]; rfl
  have hfields := initialized_header_layout d.dmem d.regs.rax d.regs.rbp.toBitVec ByteArray.empty hsize
  dsimp only at hfields
  rw [←hmem] at hfields
  have hmeta := hfields.1
  have hclass := initialized_header_runtime_meta d.dmem d.regs.rax.toBitVec d.regs.rbp.toBitVec
  dsimp only at hclass
  rw [←hmem] at hclass
  have harray : ByteArrayMemory e.dmem d.regs.rax ByteArray.empty := by
    refine ⟨hmeta,?_⟩
    intro i hi
    simp at hi
  have hrcx : e.regs.rcx = d.regs.rax := by rw [hregs]
  have hzeroE : e.regs.rbp.toBitVec = 0#64 := by simpa only [hregs] using hzero
  refine slice_legacy_setup_empty execute e base stop 7 _ hsetupCode
    (bytesAt_frame hframe hsetupOwned hcSetup)
    (fun pc hp => hs pc (by simp at hp; omega)) hzeroE ?_
  intro f hfmem _ hfregs
  have hframeF : ∀ p, owned p → f.dmem.get? p = d.dmem.get? p := by
    simpa only [hfmem] using hframe
  have hstackF := hstackE.frame owned e f caller stop
    (by rw [hfregs]) (by rw [hfregs]) (by rw [hfregs])
    (fun p _ => congrArg (fun mem : DataMem => mem.get? p) hfmem)
    (by simpa only [hsp] using hstackOwned)
  apply runsWith_post_mono (h := slice_short_returns execute f caller base stop hreturnCode
    (bytesAt_frame hframeF hreturnOwned hcReturn)
    (fun pc hp => hs pc (by simp at hp; omega)) hstackF)
  intro t ht
  have hpointer : t.data.regs.rax = d.regs.rax := by
    rw [ht.1,hfregs,hrcx]
  have hmemory : t.data.dmem = e.dmem := ht.2.1.trans hfmem
  refine ⟨ArrayReturn.of_result owned { caller with dmem := d.dmem } f.dmem f.zmms f.regs.rcx ByteArray.empty t
    ?_ hframeF ht,?_,?_,?_,hpointer,?_⟩
  · simpa only [hfmem,hfregs,hrcx] using harray
  · simpa only [hpointer,hmemory] using hfields.2.1
  · simpa only [hpointer,hmemory] using hfields.2.2.1
  · simpa [hpointer,hmemory] using hfields.2.2.2
  · simpa only [hpointer,hmemory] using hclass

/-- The original return statement follows from the full pointer/header result. -/
theorem slice_legacy_zero_returns (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d caller : MachineData) (base stop : Int64)
    (hheaderCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] →
      BytesAt e.dmem (base+58).toBitVec legacyHeaderBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩)
    (hsetupCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [89,92,94,97,102,106,117] →
      BytesAt e.dmem (base+89).toBitVec sliceLegacySetupBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hreturnCode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [156,160,163,164,165,167,169] →
      BytesAt e.dmem (base+156).toBitVec sliceShortReturnBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec legacyHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((base+89).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hzero : d.regs.rbp.toBitVec = 0#64)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hstack : SliceReturnStack d caller stop) :
    runsWith execute stop (ArrayReturn owned { caller with dmem := d.dmem } ByteArray.empty)
      16 ⟨d,base+58⟩ := by
  exact runsWith_post_mono (fun _ h => h.1) (slice_legacy_zero_at execute owned d caller base stop hheaderCode hsetupCode hreturnCode
    hcHeader hcSetup hcReturn hheaderOwned hsetupOwned hreturnOwned hstackOwned hdisjoint hs hzero
    oldCount oldTag oldWords hcount htag hwords hstack)

end Mochi.Machine.Mmap
