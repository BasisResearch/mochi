import MochiMmap.SlicePayloadEngine
import MochiMmap.U64Ready

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The actual mixed engine prepares the remaining memcpy arguments and
saves the complete output pointer in seven concrete instructions. -/
theorem slice_payload_prepare_correct (owned : BitVec 64 → Prop)
    (d : MachineData) (base : Int64) (payload : UInt64) (oldSpill : Int)
    (hc : BytesAt d.dmem (base+176).toBitVec slicePayloadPrefixBytes)
    (howned : ∀ j, j < slicePayloadPrefixBytes.length → owned ((base+176).toBitVec+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
    (hremaining : d.regs.rbx.toNat < d.regs.rbp.toNat)
    (hpayload : Mem.loadInt d.dmem d.regs.r13.toBitVec 8 = some payload.toNat)
    (hspill : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 = some oldSpill) :
    runsWith (stepLegacyVectorUsing fetchF) (base+201)
      (fun t =>
        t.data.dmem = Mem.storeInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 d.regs.rcx.toBitVec.toInt ∧
        t.data.zmms = d.zmms ∧
        t.data.regs = { d.regs with
          rdx := d.regs.rbp-d.regs.rbx
          rsi := payload+d.regs.rsi
          rdi := d.regs.rcx+d.regs.rbx+24 } ∧
        ∀ p, owned p → t.data.dmem.get? p = d.dmem.get? p)
      7 ⟨d,base+176⟩ := by
  refine slice_payload_prepare (stepLegacyVectorUsing fetchF) owned d base (base+201)
    payload oldSpill 0 _ ?_ hc howned hdisjoint ?_ hremaining hpayload hspill ?_
  · intro e pc hp hbytes
    have hrange : 176 ≤ pc ∧ pc < 201 := by simp at hp; omega
    exact slice_payload_prefix_scalar e base pc hrange.1 hrange.2 hbytes
  · intro pc hp
    have hlt : pc < 201 := by simp at hp; omega
    simpa only [show (.ofNat 201 : Int64)=201 by rfl] using before_offset base 201 pc (by decide) hlt
  · intro e hm hv hr hf
    simp only [runsWith,↓reduceIte]
    exact ⟨hm,hv,hr,hf⟩

/-- The post-memcpy reload uses all sixty-four saved pointer bits. -/
theorem slice_payload_reload_correct (d : MachineData) (base : Int64) (saved : Int)
    (hc : BytesAt d.dmem (base+206).toBitVec slicePayloadReloadBytes)
    (hspill : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 = some saved) :
    runsWith (stepLegacyVectorUsing fetchF) (base+211)
      (fun t => t.data.dmem = d.dmem ∧ t.data.zmms = d.zmms ∧
        t.data.regs = { d.regs with rcx := .ofBitVec (BitVec.ofInt 64 saved) })
      1 ⟨d,base+206⟩ := by
  refine slice_payload_reload (stepLegacyVectorUsing fetchF) d base (base+211) saved 0 _
    (slice_payload_reload_scalar d base hc) hc ?_ hspill ?_
  · simpa only [show (.ofNat 206 : Int64)=206 by rfl,show (.ofNat 211 : Int64)=211 by rfl] using
      before_offset base 211 206 (by decide) (by decide)
  · intro e hm hv hr
    simp only [runsWith,↓reduceIte]
    exact ⟨hm,hv,hr⟩

end Mochi.Machine.Mmap
