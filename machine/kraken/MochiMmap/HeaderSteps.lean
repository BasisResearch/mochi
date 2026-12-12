import MochiMmap.HeaderScalarEngine
import MochiMmap.VectorHeader
import MochiMmap.VectorFetchProof
import MochiMmap.LegacyVectorProof

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem header_count_step (d : MachineData) (base : Int64) (oldWord : Int)
    (hc : BytesAt d.dmem (base+63).toBitVec headerCountBytes)
    (hslot : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldWord) :
    (stepLegacyVectorUsing fetchF ⟨d,base+63⟩).All
      (fun t => t.data = { d with dmem := Mem.storeInt d.dmem d.regs.rax.toBitVec 4 1 } ∧
        t.pc = base+69) := by
  rw [header_count_scalar d base hc,stepWith,header_count_fetch base hc]
  simpa only [Int64.add_assoc,show (63:Int64)+6=69 by decide] using
    header_count_effect d (base+63) oldWord hslot

theorem header_pointer_step (d : MachineData) (base : Int64)
    (hc : BytesAt d.dmem (base+69).toBitVec headerPointerBytes) :
    (stepLegacyVectorUsing fetchF ⟨d,base+69⟩).All
      (fun t => t.data = { d with regs := { d.regs with rcx := d.regs.rax } } ∧
        t.pc = base+72) := by
  rw [header_pointer_scalar d base hc,stepWith,header_pointer_fetch base hc]
  simpa only [Int64.add_assoc,show (69:Int64)+3=72 by decide] using
    header_pointer_effect d (base+69)

theorem header_tag_value_step (d : MachineData) (base : Int64)
    (hc : BytesAt d.dmem (base+76).toBitVec headerTagValueBytes) :
    (stepLegacyVectorUsing fetchF ⟨d,base+76⟩).All
      (fun t => t.data = { d with regs := { d.regs with rax := 4294965249 } } ∧
        t.pc = base+81) := by
  rw [header_tag_value_scalar d base hc,stepWith,header_tag_value_fetch base hc]
  simpa only [Int64.add_assoc,show (76:Int64)+5=81 by decide] using
    header_tag_value_effect d (base+76)

theorem header_tag_store_step (d : MachineData) (base : Int64) (oldWord : Int)
    (hc : BytesAt d.dmem (base+81).toBitVec headerTagStoreBytes)
    (hslot : Mem.loadInt d.dmem (d.regs.rcx.toBitVec+6#64) 2 = some oldWord)
    (hvalue : d.regs.rax.toBitVec.take 16 = 0xf801#16) :
    (stepLegacyVectorUsing fetchF ⟨d,base+81⟩).All
      (fun t => t.data = { d with dmem := Mem.storeInt d.dmem (d.regs.rcx.toBitVec+6#64) 2 0xf801 } ∧
        t.pc = base+85) := by
  rw [header_tag_store_scalar d base hc,stepWith,header_tag_store_fetch base hc]
  simpa only [Int64.add_assoc,show (81:Int64)+4=85 by decide] using
    header_tag_store_effect d (base+81) oldWord hslot hvalue

theorem vex_header_move_step (d : MachineData) (pc : Int64)
    (hc : BytesAt d.dmem pc.toBitVec vectorMovqBytes) :
    (stepLegacyVectorUsing fetchF ⟨d,pc⟩).All
      (fun t => t.data = d.setAvxReg (.xmm .mm1) (d.regs.rbp.toBitVec.setWidth 128) ∧ t.pc = pc+5) := by
  have h0 : d.dmem.get? pc.toBitVec = some 0xc4 := by
    simpa [vectorMovqBytes] using hc 0 (by decide)
  rw [stepMixed_vex ⟨d,pc⟩ _ (Or.inl h0) (vector_movq_fetch pc hc)]
  exact vex_movq_effect d pc

theorem vex_header_unpack_step (d : MachineData) (pc : Int64)
    (hc : BytesAt d.dmem pc.toBitVec vectorUnpackBytes) :
    (stepLegacyVectorUsing fetchF ⟨d,pc⟩).All
      (fun t => t.data = d.setAvxReg (.xmm .mm0)
        ((d.zmms.get (.xmm .mm1)).take 64 ++ (d.zmms.get (.xmm .mm1)).take 64) ∧ t.pc = pc+4) := by
  have h0 : d.dmem.get? pc.toBitVec = some 0xc5 := by
    simpa [vectorUnpackBytes] using hc 0 (by decide)
  rw [stepMixed_vex ⟨d,pc⟩ _ (Or.inr h0) (vector_unpack_fetch pc hc)]
  exact vex_unpack_effect d pc

theorem vex_header_store_step (d : MachineData) (pc : Int64) (oldWord : Int)
    (hc : BytesAt d.dmem pc.toBitVec vectorStoreBytes)
    (hslot : Mem.loadInt d.dmem (d.regs.rcx.toBitVec+8#64) 16 = some oldWord) :
    (stepLegacyVectorUsing fetchF ⟨d,pc⟩).All
      (fun t => t.data = { d with
        dmem := Mem.storeInt d.dmem (d.regs.rcx.toBitVec+8#64) 16 (d.zmms.get (.xmm .mm0)).toInt } ∧ t.pc = pc+5) := by
  have h0 : d.dmem.get? pc.toBitVec = some 0xc5 := by
    simpa [vectorStoreBytes] using hc 0 (by decide)
  rw [stepMixed_vex ⟨d,pc⟩ _ (Or.inr h0) (vector_store_fetch pc hc)]
  exact vex_store_effect d pc oldWord hslot

theorem legacy_header_move_step (d : MachineData) (pc : Int64)
    (hc : BytesAt d.dmem pc.toBitVec legacyMovqBytes) :
    (stepLegacyVectorUsing fetchF ⟨d,pc⟩).All
      (fun t => t.data = d.setAvxLegacyReg (.xmm .mm0) (d.regs.rbp.toBitVec.setWidth 128) ∧ t.pc = pc+5) := by
  rw [stepLegacyVectorUsing_legacy fetchF ⟨d,pc⟩ _ (legacy_movq_fetch pc hc)]
  exact legacy_movq_effect d pc

theorem legacy_header_unpack_step (d : MachineData) (pc : Int64)
    (hc : BytesAt d.dmem pc.toBitVec legacyUnpackBytes) :
    (stepLegacyVectorUsing fetchF ⟨d,pc⟩).All
      (fun t => t.data = d.setAvxLegacyReg (.xmm .mm0)
        ((d.zmms.get (.xmm .mm0)).take 64 ++ (d.zmms.get (.xmm .mm0)).take 64) ∧ t.pc = pc+4) := by
  rw [stepLegacyVectorUsing_legacy fetchF ⟨d,pc⟩ _ (legacy_unpack_fetch pc hc)]
  exact legacy_unpack_effect d pc

theorem legacy_header_store_step (d : MachineData) (pc : Int64) (oldWord : Int)
    (hc : BytesAt d.dmem pc.toBitVec legacyStoreBytes)
    (hslot : Mem.loadInt d.dmem (d.regs.rcx.toBitVec+8#64) 16 = some oldWord) :
    (stepLegacyVectorUsing fetchF ⟨d,pc⟩).All
      (fun t => t.data = { d with
        dmem := Mem.storeInt d.dmem (d.regs.rcx.toBitVec+8#64) 16 (d.zmms.get (.xmm .mm0)).toInt } ∧ t.pc = pc+4) := by
  rw [stepLegacyVectorUsing_legacy fetchF ⟨d,pc⟩ _ (legacy_store_fetch pc hc)]
  exact legacy_store_effect d pc oldWord hslot

end Mochi.Machine.Mmap
