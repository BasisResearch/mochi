import MochiMmap.HeaderSteps
import MochiMmap.HeaderParts
import MochiMmap.HeaderFrame
import MochiMmap.LinearStep

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The seven fetched Legacy instructions initialize the complete scalar-array
header and preserve the caller-selected frame around the fresh allocation. -/
theorem legacy_header_continue (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d : MachineData) (base stop : Int64)
    (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] →
      BytesAt e.dmem (base+58).toBitVec legacyHeaderBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepLegacyVectorUsing fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+58).toBitVec legacyHeaderBytes)
    (howned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc ∈ [58,63,69,72,76,81,85] → base+.ofNat pc ≠ stop)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (cont : ∀ e : MachineData,
      e.dmem = Mem.storeInt
        (Mem.storeInt (Mem.storeInt d.dmem d.regs.rax.toBitVec 4 1)
          (d.regs.rax.toBitVec+6#64) 2 0xf801)
        (d.regs.rax.toBitVec+8#64) 16 (d.regs.rbp.toBitVec ++ d.regs.rbp.toBitVec).toInt →
      e.regs = { d.regs with rax := 4294965249, rcx := d.regs.rax } →
      e.status = d.status →
      e.zmms.get (.xmm .mm0) = d.regs.rbp.toBitVec ++ d.regs.rbp.toBitVec →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      runsWith execute stop post fuel ⟨e,base+89⟩) :
    runsWith execute stop post (fuel+7) ⟨d,base+58⟩ := by
  let moved := d.setAvxLegacyReg (.xmm .mm0) (d.regs.rbp.toBitVec.setWidth 128)
  let counted := { moved with dmem := Mem.storeInt d.dmem d.regs.rax.toBitVec 4 1 }
  let pointed := { counted with regs := { counted.regs with rcx := counted.regs.rax } }
  let unpacked := pointed.setAvxLegacyReg (.xmm .mm0)
    ((pointed.zmms.get (.xmm .mm0)).take 64 ++ (pointed.zmms.get (.xmm .mm0)).take 64)
  let valued := { unpacked with regs := { unpacked.regs with rax := 4294965249 } }
  let tagged := { valued with dmem := Mem.storeInt valued.dmem (valued.regs.rcx.toBitVec+6#64) 2 0xf801 }
  let result := { tagged with dmem := Mem.storeInt tagged.dmem (tagged.regs.rcx.toBitVec+8#64) 16 (tagged.zmms.get (.xmm .mm0)).toInt }
  have hcountFrame : ∀ p, owned p → counted.dmem.get? p = d.dmem.get? p := by
    have h := header_write_frame owned d.dmem d.regs.rax.toBitVec 0 4 1 (by decide) hdisjoint
    simpa only [BitVec.add_zero] using h
  have hcCounted : BytesAt counted.dmem (base+58).toBitVec legacyHeaderBytes :=
    bytesAt_frame hcountFrame howned hc
  have htagFrame : ∀ p, owned p → tagged.dmem.get? p = d.dmem.get? p := by
    have h := header_write_frame owned counted.dmem d.regs.rax.toBitVec 6 2 0xf801 (by decide) hdisjoint
    intro p hp
    exact (h p hp).trans (hcountFrame p hp)
  have hcTagged : BytesAt tagged.dmem (base+58).toBitVec legacyHeaderBytes :=
    bytesAt_frame htagFrame howned hc
  have htagSlot : Mem.loadInt valued.dmem (valued.regs.rcx.toBitVec+6#64) 2 = some oldTag := by
    have h := load_store_offsets_disjoint d.dmem d.regs.rax.toBitVec 0 6 4 2 1
      (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at h
    exact h.trans htag
  have hwordSlot : Mem.loadInt tagged.dmem (tagged.regs.rcx.toBitVec+8#64) 16 = some oldWords := by
    have h1 := load_store_offsets_disjoint counted.dmem d.regs.rax.toBitVec 6 8 2 16 0xf801
      (by decide) (by decide) (by decide)
    have h2 := load_store_offsets_disjoint d.dmem d.regs.rax.toBitVec 0 8 4 16 1
      (by decide) (by decide) (by decide)
    simp only [BitVec.add_zero] at h2
    exact h1.trans (h2.trans hwords)
  have hdup : tagged.zmms.get (.xmm .mm0) = d.regs.rbp.toBitVec ++ d.regs.rbp.toBitVec := by
    exact legacy_header_dup d
  have hmove := legacy_header_move_step d (base+58) (legacy_header_parts base hc).1
  have hunpack := legacy_header_unpack_step pointed (base+72)
    (legacy_header_parts base hcCounted).2.2.2.1
  have hstore := legacy_header_store_step tagged (base+85) oldWords
    (legacy_header_parts base hcTagged).2.2.2.2.2.2 hwordSlot
  simp only [Int64.add_assoc,show (58:Int64)+5=63 by decide] at hmove
  simp only [Int64.add_assoc,show (72:Int64)+4=76 by decide] at hunpack
  simp only [Int64.add_assoc,show (85:Int64)+4=89 by decide] at hstore
  refine runsWith_next execute d moved (base+58) (base+63) stop (fuel+6) post
    (hs 58 (by decide)) ?_ ?_
  · have he := hcode d 58 (by decide) hc
    simp only [show (.ofNat 58 : Int64)=58 by rfl] at he
    rw [he]
    exact hmove
  refine runsWith_next execute moved counted (base+63) (base+69) stop (fuel+5) post
    (hs 63 (by decide)) ?_ ?_
  · have he := hcode moved 63 (by decide) hc
    simp only [show (.ofNat 63 : Int64)=63 by rfl] at he
    rw [he]
    exact header_count_step moved base oldCount (legacy_header_parts base hc).2.1 hcount
  refine runsWith_next execute counted pointed (base+69) (base+72) stop (fuel+4) post
    (hs 69 (by decide)) ?_ ?_
  · have he := hcode counted 69 (by decide) hcCounted
    simp only [show (.ofNat 69 : Int64)=69 by rfl] at he
    rw [he]
    exact header_pointer_step counted base (legacy_header_parts base hcCounted).2.2.1
  refine runsWith_next execute pointed unpacked (base+72) (base+76) stop (fuel+3) post
    (hs 72 (by decide)) ?_ ?_
  · have he := hcode pointed 72 (by decide) hcCounted
    simp only [show (.ofNat 72 : Int64)=72 by rfl] at he
    rw [he]
    exact hunpack
  refine runsWith_next execute unpacked valued (base+76) (base+81) stop (fuel+2) post
    (hs 76 (by decide)) ?_ ?_
  · have he := hcode unpacked 76 (by decide) hcCounted
    simp only [show (.ofNat 76 : Int64)=76 by rfl] at he
    rw [he]
    exact header_tag_value_step unpacked base (legacy_header_parts base hcCounted).2.2.2.2.1
  refine runsWith_next execute valued tagged (base+81) (base+85) stop (fuel+1) post
    (hs 81 (by decide)) ?_ ?_
  · have he := hcode valued 81 (by decide) hcCounted
    simp only [show (.ofNat 81 : Int64)=81 by rfl] at he
    rw [he]
    exact header_tag_store_step valued base oldTag (legacy_header_parts base hcCounted).2.2.2.2.2.1
      htagSlot (by
        change (4294965249 : UInt64).toBitVec.take 16 = 0xf801#16
        decide)
  refine runsWith_next execute tagged result (base+85) (base+89) stop fuel post
    (hs 85 (by decide)) ?_ ?_
  · have he := hcode tagged 85 (by decide) hcTagged
    simp only [show (.ofNat 85 : Int64)=85 by rfl] at he
    rw [he]
    exact hstore
  apply cont result
  · change Mem.storeInt tagged.dmem (d.regs.rax.toBitVec+8#64) 16
      (tagged.zmms.get (.xmm .mm0)).toInt = _
    rw [hdup]
    rfl
  · rfl
  · rfl
  · exact hdup
  · change ∀ p, owned p → (Mem.storeInt tagged.dmem (d.regs.rax.toBitVec+8#64)
      16 (tagged.zmms.get (.xmm .mm0)).toInt).get? p = d.dmem.get? p
    rw [hdup]
    exact initialized_header_frame owned d.dmem d.regs.rax.toBitVec d.regs.rbp.toBitVec hdisjoint

end Mochi.Machine.Mmap
