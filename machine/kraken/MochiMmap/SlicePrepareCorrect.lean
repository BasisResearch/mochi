import MochiMmap.SlicePrepare
import MochiMmap.SlicePrefixEngine

namespace Mochi.Machine.Mmap

/-- The fetched mixed SSE/VEX/scalar engine executes all seventeen prefix
instructions and reaches allocation with the exact existing Lean slice bounds. -/
theorem slice_prepare_correct (owned : BitVec 64 → Prop)
    (m : Mochi.Disk.Mmap) (i n : Nat) (a b : UInt64) (d : MachineData) (base : Int64)
    (hc : BytesAt d.dmem base.toBitVec sliceBodyPrefixBytes)
    (howned : ∀ j, j < sliceBodyPrefixBytes.length → owned (base.toBitVec+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (d.regs.rdi.toBitVec+8#64+BitVec.ofNat 64 j))
    (hdis : ∀ offset : Nat, offset ∈ [8,16,24,32] → ∀ p, owned p → ∀ j, j < 8 →
      p ≠ d.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 j)
    (w8 w16 w24 w32 : Int)
    (h8 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-8#64) 8 = some w8)
    (h16 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-16#64) 8 = some w16)
    (h24 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-24#64) 8 = some w24)
    (h32 : Mem.loadInt d.dmem (d.regs.rsp.toBitVec-32#64) 8 = some w32)
    (hsize : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8 = some m.model.size)
    (hbound : m.model.size < 2^63) (hi : NatArgument i a) (hn : NatArgument n b)
    (ha : d.regs.rsi = offsetWord a) (hb : d.regs.rdx = offsetWord b) :
    runsWith (stepLegacyVectorUsing fetchF) (base+53)
      (fun t => t.data.regs.rsi.toNat = min i m.model.size ∧
        t.data.regs.rbp.toNat = min n (m.model.size-min i m.model.size) ∧
        m.model.extract t.data.regs.rsi.toNat (t.data.regs.rsi.toNat+t.data.regs.rbp.toNat) =
          m.slice i n ∧
        t.data.regs.rdi.toNat = t.data.regs.rbp.toNat+24 ∧
        t.data.regs.r12 = t.data.regs.rsi ∧ t.data.regs.r13 = d.regs.rdi ∧
        t.data.regs.rsp = d.regs.rsp-56 ∧ t.data.regs.rbx.toBitVec.take 8 = 0#8 ∧
        t.data.dmem = (sliceSavedData d).dmem ∧ t.data.zmms = d.zmms ∧
        ∀ p, owned p → t.data.dmem.get? p = d.dmem.get? p)
      17 ⟨d,base⟩ := by
  exact slice_prepare_loaded (stepLegacyVectorUsing fetchF) owned m i n a b d base
    (fun e pc hp hbytes => slice_prefix_scalar e base pc hp hbytes) hc howned hsizeOwned hdis
    w8 w16 w24 w32 h8 h16 h24 h32 hsize hbound hi hn ha hb

end Mochi.Machine.Mmap
