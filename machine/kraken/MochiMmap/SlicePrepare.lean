import MochiMmap.SliceSave
import MochiMmap.SliceClamp

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Seventeen actual prefix instructions prepare the slice allocation with
the original Lean slice bounds for every Nat offset and length, preserving
selected caller memory and the saved-register snapshot. -/
theorem slice_prepare_loaded (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (m : Mochi.Disk.Mmap) (i n : Nat) (a b : UInt64) (d : MachineData) (base : Int64)
    (hcode : ∀ (e : MachineData) (pc : Nat), pc < 53 → BytesAt e.dmem base.toBitVec sliceBodyPrefixBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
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
    runsWith execute (base+53)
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
  have hsizeNat : m.model.size.toUInt64.toNat = m.model.size := by
    simp [Nat.toUInt64,Nat.mod_eq_of_lt (show m.model.size < 2^64 by omega)]
  apply slice_save_loaded execute owned d base (base+53) 11 _
    (fun e pc hp hbytes => hcode e pc (by omega) hbytes) hc howned hdis
    (fun pc hp => before_offset base 53 pc (by decide) (by omega))
    w8 w16 w24 w32 h8 h16 h24 h32
  intro e hregs hmem hzmms hframe
  have hload : Mem.loadInt e.dmem (e.regs.rdi.toBitVec+8#64) 8 = some m.model.size.toUInt64.toNat := by
    have hrdi : e.regs.rdi = d.regs.rdi := by
      rw [hregs]
      rfl
    rw [hrdi,loadInt_frame _ _ hframe hsizeOwned,hsizeNat]
    exact hsize
  apply slice_clamp_loaded execute e base (base+53) m.model.size.toUInt64 0 _
    (fun f pc _ hp hbytes => hcode f pc hp hbytes) (bytesAt_frame hframe howned hc)
    (fun pc _ hp => before_offset base 53 pc (by decide) hp) hload
    (by simpa only [hsizeNat] using hbound)
  intro f hfmem hfzmms hfsp hfr13 _ _ hfstart hfr12 hflen hfall hfcounter
  have hesi : e.regs.rsi = offsetWord a := by
    rw [hregs]
    exact ha
  have hedx : e.regs.rdx = offsetWord b := by
    rw [hregs]
    exact hb
  have hstart : f.regs.rsi = (clampWords m.model.size.toUInt64 a b).1 := by
    simpa only [hesi,clampWords,minWord_comm (offsetWord a) m.model.size.toUInt64] using hfstart
  have hlen : f.regs.rbp = (clampWords m.model.size.toUInt64 a b).2 := by
    simpa only [hesi,hedx,clampWords,minWord_comm (offsetWord a) m.model.size.toUInt64] using hflen
  have hclamp := clampWords_toNat m.model.size.toUInt64 a b i n
    (by simpa only [hsizeNat] using hbound) hi hn
  rw [hsizeNat] at hclamp
  simp only [runsWith,↓reduceIte]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hfcounter,hfmem.trans hmem,hfzmms.trans hzmms,?_⟩
  · rw [hstart]
    exact hclamp.1
  · rw [hlen]
    exact hclamp.2
  · rw [hstart,hlen]
    exact clamp_slice_eq m.model i n a b hbound hi hn
  · rw [hfall,←hflen]
    rw [UInt64.toNat_add]
    have hlenbound : f.regs.rbp.toNat < 2^63 := by rw [hlen,hclamp.2]; omega
    simp [Nat.mod_eq_of_lt (show f.regs.rbp.toNat+24 < 2^64 by omega)]
  · exact hfr12.trans hfstart.symm
  · rw [hfr13,hregs]
    rfl
  · rw [hfsp,hregs]
    apply UInt64.toBitVec_inj.mp
    simp [sliceSavedData,pushedData,Reg64s.set64,BitVec.sub_sub]
  · intro p hp
    rw [hfmem]
    exact hframe p hp


theorem slice_prepare_refines (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (m : Mochi.Disk.Mmap) (i n : Nat) (a b : UInt64) (d : MachineData) (base : Int64)
    (hcode : ∀ (e : MachineData) (pc : Nat), pc < 53 →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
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
    runsWith execute (base+53)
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
  exact slice_prepare_loaded execute owned m i n a b d base
    (fun e pc hp _ => hcode e pc hp) hc howned hsizeOwned hdis
    w8 w16 w24 w32 h8 h16 h24 h32 hsize hbound hi hn ha hb

end Mochi.Machine.Mmap
