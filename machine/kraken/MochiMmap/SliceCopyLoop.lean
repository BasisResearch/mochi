import MochiMmap.SliceCopyIteration
import MochiMmap.SliceCopyFrame
import MochiMmap.SliceCopyMemory

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A nonempty slice lying within the saved header is copied completely.
Every iteration fetches the real loop bytes and preserves the selected frame. -/
theorem slice_copy_header_loop (execute : MachineState → Effects)
    (owned : BitVec 64 → Prop) (remaining : Nat) (d : MachineData) (base stop : Int64)
    (start len k : Nat) (source : Nat → UInt8) (fuel : Nat) (post : MachineState → Prop)
    (hcode : ∀ e : MachineData, ∀ pc : Nat, pc ∈ [128,132,136,138,143,147,151,154] →
      BytesAt e.dmem (base+128).toBitVec sliceCopyLoopBytes →
      execute ⟨e,base+.ofNat pc⟩ = stepWith fetchF ⟨e,base+.ofNat pc⟩)
    (hc : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (howned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < len → owned (d.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64))
    (hdisjoint : ∀ p, owned p → ∀ j, j < len → p ≠ d.regs.rcx.toBitVec+BitVec.ofNat 64 j+24#64)
    (hs : ∀ pc : Nat, pc ∈ [128,132,136,138,143,147,151,154] → base+.ofNat pc ≠ stop)
    (hbound : start+len ≤ 16) (hstart : d.regs.r12.toNat = start)
    (hlen : d.regs.rbp.toNat = len) (hk : d.regs.rbx.toNat = k)
    (hkl : k < len) (hcount : k+remaining = len)
    (hread : ∀ j, j < len → Mem.loadInt d.dmem
      (d.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64) 1 = some (source j).toNat)
    (hwrite : ∀ j, j < len → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rcx.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some old)
    (hprefix : ∀ j, j < k → Mem.loadInt d.dmem
      (d.regs.rcx.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some (source j).toNat)
    (cont : ∀ e : MachineData, SliceCopyFrame owned d e → e.regs.rbx.toNat = len →
      (∀ j, j < len → Mem.loadInt e.dmem
        (e.regs.rcx.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some (source j).toNat) →
      runsWith execute stop post fuel ⟨e,base+156⟩) :
    runsWith execute stop post (fuel+8*remaining) ⟨d,base+128⟩ := by
  induction remaining generalizing d k with
  | zero => omega
  | succ remaining ih =>
    have hhead : (d.regs.r12.toBitVec+d.regs.rbx.toBitVec).toNat < 16 := by
      simp only [BitVec.toNat_add,UInt64.toNat_toBitVec,hstart,hk]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hcounter : d.regs.rbx.toBitVec = BitVec.ofNat 64 k := by
      rw [←hk]
      simp
    obtain ⟨oldByte,hslot⟩ := hwrite k hkl
    apply runsWith_fuel_mono (n := (fuel+8*remaining)+8) (by omega)
    refine slice_copy_iteration execute owned d base stop (source k) oldByte (fuel+8*remaining) post
      hcode hc howned ?_ hs hhead ?_ ?_ ?_
    · intro p hp
      simpa only [hcounter] using hdisjoint p hp k hkl
    · simpa only [hcounter] using hread k hkl
    · simpa only [hcounter] using hslot
    · intro e hmem hvec hregs hframe
      have hf := SliceCopyFrame.of_step (source k).toUInt64 (d.regs.rbx+1)
        (d.regs.r12+d.regs.rbx) hregs hvec hframe
      have hrcx : e.regs.rcx = d.regs.rcx := by rw [hregs]
      have hrdx : e.regs.rdx = d.regs.rdx := by rw [hregs]
      have hr12 : e.regs.r12 = d.regs.r12 := by rw [hregs]
      have hrbp : e.regs.rbp = d.regs.rbp := by rw [hregs]
      have hk' : e.regs.rbx.toNat = k+1 := by
        rw [hregs,UInt64.toNat_add,hk,show (1:UInt64).toNat=1 by rfl]
        exact Nat.mod_eq_of_lt (by omega)
      have hnew : Mem.loadInt e.dmem
          (e.regs.rcx.toBitVec+BitVec.ofNat 64 k+24#64) 1 = some (source k).toNat := by
        rw [hmem,hrcx,hcounter]
        exact load_stored_byte d.dmem _ (source k)
      have hother : ∀ j, j < len → j ≠ k →
          Mem.loadInt e.dmem (e.regs.rcx.toBitVec+BitVec.ofNat 64 j+24#64) 1 =
            Mem.loadInt d.dmem (d.regs.rcx.toBitVec+BitVec.ofNat 64 j+24#64) 1 := by
        intro j hj hne
        rw [hmem,hrcx,hcounter]
        exact load_store_byte_other d.dmem _ _ _
          (payload_address_ne d.regs.rcx.toBitVec j k (by omega) (by omega) hne)
      have hprefix' : ∀ j, j < k+1 → Mem.loadInt e.dmem
          (e.regs.rcx.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some (source j).toNat := by
        intro j hj
        by_cases heq : j = k
        · simpa only [heq] using hnew
        · rw [hother j (by omega) heq]
          exact hprefix j (by omega)
      have hend : d.regs.rbp.toBitVec = d.regs.rbx.toBitVec+1 ↔ len = k+1 := by
        constructor
        · intro he
          have hh := congrArg BitVec.toNat he
          simpa only [BitVec.toNat_add,UInt64.toNat_toBitVec,hlen,hk,
            show (1:BitVec 64).toNat=1 by rfl,Nat.mod_eq_of_lt (show k+1 < 2^64 by omega)] using hh
        · intro he
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add,UInt64.toNat_toBitVec,hlen,hk,he,
            show (1:BitVec 64).toNat=1 by rfl,Nat.mod_eq_of_lt (show k+1 < 2^64 by omega)]
      simp only [hend]
      by_cases hlast : len = k+1
      · simp only [hlast,↓reduceIte]
        apply runsWith_fuel_mono (n := fuel) (by omega)
        apply cont e hf (hk'.trans hlast.symm)
        simpa only [hlast] using hprefix'
      · simp only [hlast,↓reduceIte]
        apply ih e (k+1)
        · exact bytesAt_frame hframe howned hc
        · simpa only [hrdx] using hsourceOwned
        · simpa only [hrcx] using hdisjoint
        · simpa only [hr12] using hstart
        · simpa only [hrbp] using hlen
        · exact hk'
        · omega
        · omega
        · intro j hj
          rw [hrdx]
          have hload := loadInt_frame (d.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64) 1 hframe
            (fun i hi => by
              have hi0 : i = 0 := by omega
              subst i
              simpa only [BitVec.add_zero] using hsourceOwned j hj)
          rw [hload]
          exact hread j hj
        · intro j hj
          by_cases heq : j = k
          · exact ⟨(source j).toNat,by simpa [heq] using hnew⟩
          · rw [hother j hj heq]
            exact hwrite j hj
        · exact hprefix'
        · intro f hff hlenf hcopied
          exact cont f (hf.trans hff) hlenf hcopied

end Mochi.Machine.Mmap
