import MochiMmap.SlicePayloadFetch
import MochiMmap.Stack
import MochiMmap.EqClamp

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- The payload block prepares the exact remaining memcpy arguments and
saves the output pointer in its concrete stack spill slot. -/
theorem slice_payload_prepare (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (d : MachineData) (base stop : Int64)
    (payload : UInt64) (oldSpill : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [176,179,181,184,189,193,198] →
      BytesAt e.dmem (base+176).toBitVec slicePayloadPrefixBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+176).toBitVec slicePayloadPrefixBytes)
    (howned : ∀ j, j < slicePayloadPrefixBytes.length → owned ((base+176).toBitVec+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 8 → p ≠ d.regs.rsp.toBitVec+8#64+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc ∈ [176,179,181,184,189,193,198] → base+.ofNat pc ≠ stop)
    (hremaining : d.regs.rbx.toNat < d.regs.rbp.toNat)
    (hpayload : Mem.loadInt d.dmem d.regs.r13.toBitVec 8 = some payload.toNat)
    (hspill : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 = some oldSpill)
    (cont : ∀ e : MachineData,
      e.dmem = Mem.storeInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 d.regs.rcx.toBitVec.toInt →
      e.zmms = d.zmms →
      e.regs = { d.regs with
        rdx := d.regs.rbp-d.regs.rbx
        rsi := payload+d.regs.rsi
        rdi := d.regs.rcx+d.regs.rbx+24 } →
      (∀ p, owned p → e.dmem.get? p = d.dmem.get? p) →
      runsWith execute stop post fuel ⟨e,base+201⟩) :
    runsWith execute stop post (fuel+7) ⟨d,base+176⟩ := by
  have hframe : ∀ p, owned p →
      (Mem.storeInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 d.regs.rcx.toBitVec.toInt).get? p =
        d.dmem.get? p := by
    intro p hp
    exact Mem.get?_storeInt_of_ne d.dmem (d.regs.rsp.toBitVec+8#64) p 8
      d.regs.rcx.toBitVec.toInt (hdisjoint p hp)
  have hcAfter := bytesAt_frame hframe howned hc
  refine runsWith_step (hcode _ 176 (by decide) hc) (hs 176 (by decide)) (slice_payload_fetch_176 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 179 (by decide) hc) (hs 179 (by decide)) (slice_payload_fetch_179 base hc) ?_
  simp_mmap_at
  simp only [show ¬d.regs.rbp.toNat ≤ d.regs.rbx.toNat by omega,↓reduceIte,Effects.All]
  refine runsWith_step (hcode _ 181 (by decide) hc) (hs 181 (by decide)) (slice_payload_fetch_181 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 184 (by decide) hc) (hs 184 (by decide)) (slice_payload_fetch_184 base hc) ?_
  simp_mmap_at
  refine runsWith_step (hcode _ 189 (by decide) hc) (hs 189 (by decide)) (slice_payload_fetch_189 base hc) ?_
  simp_mmap_at
  simp [hpayload,Effects.All]
  refine runsWith_step (hcode _ 193 (by decide) hc) (hs 193 (by decide)) (slice_payload_fetch_193 base hc) ?_
  simp_mmap_at
  simp [MachineData.store,hspill,Effects.All]
  refine runsWith_step (hcode _ 198 (by decide) hcAfter) (hs 198 (by decide)) (slice_payload_fetch_198 base hcAfter) ?_
  simp_mmap_at
  apply cont
  all_goals first | rfl | exact hframe

/-- The real post-memcpy instruction reloads the complete saved output pointer. -/
theorem slice_payload_reload (execute : MachineState → Effects) (d : MachineData)
    (base stop : Int64) (saved : Int) (fuel : Nat) (post : MachineState → Prop)
    (hcode : execute ⟨d,base+206⟩ = stepWith fetchF ⟨d,base+206⟩)
    (hc : BytesAt d.dmem (base+206).toBitVec slicePayloadReloadBytes)
    (hs : base+206 ≠ stop)
    (hspill : Mem.loadInt d.dmem (d.regs.rsp.toBitVec+8#64) 8 = some saved)
    (cont : ∀ e : MachineData, e.dmem = d.dmem → e.zmms = d.zmms →
      e.regs = { d.regs with rcx := .ofBitVec (BitVec.ofInt 64 saved) } →
      runsWith execute stop post fuel ⟨e,base+211⟩) :
    runsWith execute stop post (fuel+1) ⟨d,base+206⟩ := by
  refine runsWith_step hcode hs (slice_payload_fetch_206 base hc) ?_
  simp_mmap_at
  simp [hspill,Effects.All]
  apply cont
  all_goals rfl

end Mochi.Machine.Mmap
