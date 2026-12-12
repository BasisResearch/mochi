import MochiMmap.MemcpyRuntime
import MochiMmap.ByteArrayFrame

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The copied suffix and protected saved-header prefix reconstruct the exact
existing Lean ByteArray representation after the standard memcpy return. -/
theorem memcpy_array_complete (owned : BitVec 64 → Prop)
    (d : MachineData) (t : MachineState) (pointer : UInt64) (B : ByteArray) (k : Nat)
    (hk : k ≤ B.size) (hlen : d.regs.rdx.toNat = B.size-k)
    (hdest : d.regs.rdi.toBitVec = pointer.toBitVec+BitVec.ofNat 64 k+24#64)
    (hmeta : ByteArrayMeta d.dmem pointer B)
    (htagOwned : ∀ i, i < 1 → owned (pointer.toBitVec+7#64+BitVec.ofNat 64 i))
    (hsizeOwned : ∀ i, i < 8 → owned (pointer.toBitVec+8#64+BitVec.ofNat 64 i))
    (hprefixOwned : ∀ j, j < k → owned (pointer.toBitVec+BitVec.ofNat 64 j+24#64))
    (hprefix : ∀ j, j < k → Mem.loadInt d.dmem
      (pointer.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some (B[j]?.getD 0).toNat)
    (hret : MemcpyReturn owned d (fun j => B[k+j]?.getD 0) t) :
    ByteArrayMemory t.data.dmem pointer B := by
  refine ⟨hmeta.frame hret.memory htagOwned hsizeOwned,?_⟩
  intro i hi
  by_cases hfirst : i.toNat < k
  · have hframe := loadInt_frame (pointer.toBitVec+BitVec.ofNat 64 i.toNat+24#64) 1
      hret.memory (fun j hj => by
        have hj0 : j = 0 := by omega
        subst j
        simpa only [BitVec.add_zero] using hprefixOwned i.toNat hfirst)
    have h := hframe.trans (hprefix i.toNat hfirst)
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using h
  · have hsum : k+(i.toNat-k) = i.toNat := by omega
    have hcopied := hret.copied (i.toNat-k) (by rw [hlen]; omega)
    have haddr : (pointer.toBitVec+BitVec.ofNat 64 k+24#64)+BitVec.ofNat 64 (i.toNat-k) =
        pointer.toBitVec+i+24#64 := by
      calc
        _ = pointer.toBitVec+BitVec.ofNat 64 k+BitVec.ofNat 64 (i.toNat-k)+24#64 := by ac_rfl
        _ = pointer.toBitVec+BitVec.ofNat 64 (k+(i.toNat-k))+24#64 := by
          simp only [BitVec.ofNat_add,BitVec.add_assoc]
        _ = pointer.toBitVec+i+24#64 := by
          rw [hsum]
          simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simpa only [hdest,haddr,hsum] using hcopied

end Mochi.Machine.Mmap
