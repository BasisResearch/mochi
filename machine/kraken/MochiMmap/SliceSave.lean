import MochiMmap.Stack
import MochiMmap.SliceBodyFetch
import MochiMmap.EqClamp

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Register and memory snapshot after the four saves and 24-byte reservation.
The execution theorem separately quantifies over the resulting arithmetic flags. -/
def sliceSavedData (d : MachineData) : MachineData :=
  let d1 := pushedData d .r13
  let d2 := { d1 with regs := d1.regs.set64 .r13 (d1.regs.get64 .rdi) }
  let d3 := pushedData d2 .r12
  let d4 := pushedData d3 .rbp
  let d5 := pushedData d4 .rbx
  { d5 with regs := d5.regs.set64 .rsp (d5.regs.get64 .rsp-24#64) }

/-- The first six fetched instructions save the caller registers and preserve
all selected bytes outside the four stack slots. -/
theorem slice_save_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (d : MachineData) (base stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ (e : MachineData) (pc : Nat), pc < 13 → BytesAt e.dmem base.toBitVec sliceBodyPrefixBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
    (howned : ∀ i, i < sliceBodyPrefixBytes.length → owned (base.toBitVec+BitVec.ofNat 64 i))
    (hdis : ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 13 → base+.ofNat pc ≠ stop)
    (w8 w16 w24 w32 : Int)
    (h8 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-32#64) 8 = some w32)
    (cont : ∀ e : MachineData, e.regs = (sliceSavedData d).regs →
      e.dmem = (sliceSavedData d).dmem → e.zmms = d.zmms →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      runsWith execute stop post fuel ⟨e,base+13⟩) :
    runsWith execute stop post (fuel+6) ⟨d,base⟩ := by
  let d1 := pushedData d .r13
  let d2 : MachineData := { d1 with regs := d1.regs.set64 .r13 (d1.regs.get64 .rdi) }
  let d3 := pushedData d2 .r12
  let d4 := pushedData d3 .rbp
  let d5 := pushedData d4 .rbx
  have hs2 : Mem.loadInt d2.dmem (d2.regs.rsp.toBitVec-8#64) 8 = some w16 := by
    simpa [d1,d2,pushedData,Reg64s.set64,BitVec.sub_sub] using
      (pushedData_lower_slot d .r13 16 (by decide) (by decide)).trans h16
  have hs3 : Mem.loadInt d3.dmem (d3.regs.rsp.toBitVec-8#64) 8 = some w24 := by
    have h1 := (pushedData_lower_slot d .r13 24 (by decide) (by decide)).trans h24
    have h2 := pushedData_lower_slot d2 .r12 16 (by decide) (by decide)
    simp [d1,d2,d3,pushedData,Reg64s.set64,BitVec.sub_sub] at h1 h2 ⊢
    exact h2.trans h1
  have hs4 : Mem.loadInt d4.dmem (d4.regs.rsp.toBitVec-8#64) 8 = some w32 := by
    have h1 := (pushedData_lower_slot d .r13 32 (by decide) (by decide)).trans h32
    have h2 := pushedData_lower_slot d2 .r12 24 (by decide) (by decide)
    have h3 := pushedData_lower_slot d3 .rbp 16 (by decide) (by decide)
    simp [d1,d2,d3,d4,pushedData,Reg64s.set64,BitVec.sub_sub] at h1 h2 h3 ⊢
    exact h3.trans (h2.trans h1)
  have hf1 := pushedData_protected owned d .r13 (hdis 8 (by decide))
  have hd2 : ∀ p, owned p → ∀ j, j < 8 → p ≠ d2.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j := by
    simpa [d1,d2,pushedData,Reg64s.set64,BitVec.sub_sub] using hdis 16 (by decide)
  have hf2 := pushedData_protected owned d2 .r12 hd2
  have hd3 : ∀ p, owned p → ∀ j, j < 8 → p ≠ d3.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j := by
    simpa [d1,d2,d3,pushedData,Reg64s.set64,BitVec.sub_sub] using hdis 24 (by decide)
  have hf3 := pushedData_protected owned d3 .rbp hd3
  have hd4 : ∀ p, owned p → ∀ j, j < 8 → p ≠ d4.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 j := by
    simpa [d1,d2,d3,d4,pushedData,Reg64s.set64,BitVec.sub_sub] using hdis 32 (by decide)
  have hf4 := pushedData_protected owned d4 .rbx hd4
  have hc1 := bytesAt_frame hf1 howned hc
  have hc2 : BytesAt d2.dmem base.toBitVec sliceBodyPrefixBytes := hc1
  have hc3 := bytesAt_frame hf2 howned hc2
  have hc4 := bytesAt_frame hf3 howned hc3
  have hc5 := bytesAt_frame hf4 howned hc4
  apply push_continue execute fetchF d base stop 2 (fuel+5) .r13 w8 post
    (by simpa using hcode d 0 (by decide) hc) (by simpa using hs 0 (by decide))
    (by simpa using slice_body_fetch_0 base hc) h8
  change runsWith execute stop post (fuel+5) ⟨d1,base+2⟩
  refine runsWith_step (hcode _ 2 (by decide) hc1) (hs 2 (by decide)) (slice_body_fetch_2 base hc1) ?_
  simp_mmap_at
  change runsWith execute stop post (fuel+4) ⟨d2,base+5⟩
  apply push_continue execute fetchF d2 (base+5) stop 2 (fuel+3) .r12 w16 post
    (hcode d2 5 (by decide) hc2) (hs 5 (by decide)) (slice_body_fetch_5 base hc2) hs2
  simp only [Int64.add_assoc]
  change runsWith execute stop post (fuel+3) ⟨d3,base+7⟩
  apply push_continue execute fetchF d3 (base+7) stop 1 (fuel+2) .rbp w24 post
    (hcode d3 7 (by decide) hc3) (hs 7 (by decide)) (slice_body_fetch_7 base hc3) hs3
  simp only [Int64.add_assoc]
  change runsWith execute stop post (fuel+2) ⟨d4,base+8⟩
  apply push_continue execute fetchF d4 (base+8) stop 1 (fuel+1) .rbx w32 post
    (hcode d4 8 (by decide) hc4) (hs 8 (by decide)) (slice_body_fetch_8 base hc4) hs4
  simp only [Int64.add_assoc]
  change runsWith execute stop post (fuel+1) ⟨d5,base+9⟩
  refine runsWith_step (hcode _ 9 (by decide) hc5) (hs 9 (by decide)) (slice_body_fetch_9 base hc5) ?_
  simp_mmap_at
  change runsWith execute stop post fuel ⟨_,base+13⟩
  apply cont
  · rfl
  · rfl
  · rfl
  · intro p hp
    exact (hf4 p hp).trans ((hf3 p hp).trans ((hf2 p hp).trans (hf1 p hp)))


theorem slice_save_continue (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (d : MachineData) (base stop : Int64) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ (e : MachineData) (pc : Nat), pc < 13 →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
    (howned : ∀ i, i < sliceBodyPrefixBytes.length → owned (base.toBitVec+BitVec.ofNat 64 i))
    (hdis : ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 13 → base+.ofNat pc ≠ stop)
    (w8 w16 w24 w32 : Int)
    (h8 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-32#64) 8 = some w32)
    (cont : ∀ e : MachineData, e.regs = (sliceSavedData d).regs →
      e.dmem = (sliceSavedData d).dmem → e.zmms = d.zmms →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      runsWith execute stop post fuel ⟨e,base+13⟩) :
    runsWith execute stop post (fuel+6) ⟨d,base⟩ := by
  exact slice_save_loaded execute owned d base stop fuel post
    (fun e pc hp _ => hcode e pc hp) hc howned hdis hs
    w8 w16 w24 w32 h8 h16 h24 h32 cont

end Mochi.Machine.Mmap
