import MochiMmap.VexHeaderInit
import MochiMmap.LegacyHeaderInit
import MochiMmap.U64Ready

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Seven actual header instructions establish the existing Lean ByteArray
metadata, reference count, element width and capacity. -/
theorem vex_header_correct (owned : BitVec 64 → Prop)
    (d : MachineData) (base : Int64) (B : ByteArray)
    (hc : BytesAt d.dmem (base+58).toBitVec vexHeaderBytes)
    (howned : ∀ j, j < vexHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hsize : B.size = d.regs.rbp.toNat) :
    runsWith (stepLegacyVectorUsing fetchF) (base+90)
      (fun t => ByteArrayMeta t.data.dmem d.regs.rax B ∧
        Mem.loadInt t.data.dmem d.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (d.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (d.regs.rax.toBitVec+16#64) 8 = some B.size ∧
        t.data.regs = { d.regs with rax := 4294965249, rcx := d.regs.rax } ∧
        t.data.status = d.status ∧
        ∀ p, owned p → t.data.dmem.get? p = d.dmem.get? p)
      7 ⟨d,base+58⟩ := by
  refine vex_header_continue (stepLegacyVectorUsing fetchF) owned d base (base+90) 0 _
    (fun _ _ _ _ => rfl) hc howned hdisjoint ?_ oldCount oldTag oldWords hcount htag hwords ?_
  · intro pc hp
    have hlt : pc < 90 := by
      simp at hp
      omega
    simpa only [show (.ofNat 90 : Int64)=90 by rfl] using
      before_offset base 90 pc (by decide) hlt
  · intro e hmem hregs hflags _ hframe
    simp only [runsWith,↓reduceIte]
    have hfields := initialized_header_layout d.dmem d.regs.rax d.regs.rbp.toBitVec B hsize
    dsimp only at hfields
    rw [←hmem] at hfields
    exact ⟨hfields.1,hfields.2.1,hfields.2.2.1,hfields.2.2.2,hregs,hflags,hframe⟩

/-- Seven actual header instructions establish the existing Lean ByteArray
metadata, reference count, element width and capacity. -/
theorem legacy_header_correct (owned : BitVec 64 → Prop)
    (d : MachineData) (base : Int64) (B : ByteArray)
    (hc : BytesAt d.dmem (base+58).toBitVec legacyHeaderBytes)
    (howned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hsize : B.size = d.regs.rbp.toNat) :
    runsWith (stepLegacyVectorUsing fetchF) (base+89)
      (fun t => ByteArrayMeta t.data.dmem d.regs.rax B ∧
        Mem.loadInt t.data.dmem d.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (d.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (d.regs.rax.toBitVec+16#64) 8 = some B.size ∧
        t.data.regs = { d.regs with rax := 4294965249, rcx := d.regs.rax } ∧
        t.data.status = d.status ∧
        ∀ p, owned p → t.data.dmem.get? p = d.dmem.get? p)
      7 ⟨d,base+58⟩ := by
  refine legacy_header_continue (stepLegacyVectorUsing fetchF) owned d base (base+89) 0 _
    (fun _ _ _ _ => rfl) hc howned hdisjoint ?_ oldCount oldTag oldWords hcount htag hwords ?_
  · intro pc hp
    have hlt : pc < 89 := by
      simp at hp
      omega
    simpa only [show (.ofNat 89 : Int64)=89 by rfl] using
      before_offset base 89 pc (by decide) hlt
  · intro e hmem hregs hflags _ hframe
    simp only [runsWith,↓reduceIte]
    have hfields := initialized_header_layout d.dmem d.regs.rax d.regs.rbp.toBitVec B hsize
    dsimp only at hfields
    rw [←hmem] at hfields
    exact ⟨hfields.1,hfields.2.1,hfields.2.2.1,hfields.2.2.2,hregs,hflags,hframe⟩

end Mochi.Machine.Mmap
