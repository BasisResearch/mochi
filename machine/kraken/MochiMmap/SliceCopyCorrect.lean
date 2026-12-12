import MochiMmap.SliceCopyLoop
import MochiMmap.ByteArrayFrame
import MochiMmap.U64Ready

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A nonempty saved-header slice becomes the exact existing Lean array
representation after at most 128 concrete copy-loop instructions. -/
theorem slice_copy_header_correct (owned : BitVec 64 → Prop)
    (d : MachineData) (base : Int64) (start : Nat) (B : ByteArray)
    (hc : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (howned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < B.size → owned (d.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64))
    (hdisjoint : ∀ p, owned p → ∀ j, j < B.size → p ≠ d.regs.rcx.toBitVec+BitVec.ofNat 64 j+24#64)
    (hbound : start+B.size ≤ 16) (hne : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hlen : d.regs.rbp.toNat = B.size)
    (hk : d.regs.rbx.toNat = 0)
    (hmeta : ByteArrayMeta d.dmem d.regs.rcx B)
    (htagOwned : ∀ j, j < 1 → owned (d.regs.rcx.toBitVec+7#64+BitVec.ofNat 64 j))
    (hsizeOwned : ∀ j, j < 8 → owned (d.regs.rcx.toBitVec+8#64+BitVec.ofNat 64 j))
    (hread : ∀ j, j < B.size → Mem.loadInt d.dmem
      (d.regs.rdx.toBitVec+BitVec.ofNat 64 j+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hwrite : ∀ j, j < B.size → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rcx.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some old) :
    runsWith (stepLegacyVectorUsing fetchF) (base+156)
      (fun t => ByteArrayMemory t.data.dmem d.regs.rcx B ∧
        SliceCopyFrame owned d t.data ∧ t.data.regs.rbx.toNat = B.size)
      (8*B.size) ⟨d,base+128⟩ := by
  rw [←Nat.zero_add (8*B.size)]
  refine slice_copy_header_loop (stepLegacyVectorUsing fetchF) owned B.size d base (base+156)
    start B.size 0 (fun j => B[j]?.getD 0) 0 _ ?_ hc howned hsourceOwned hdisjoint ?_
    hbound hstart hlen hk hne (by omega) hread hwrite (by omega) ?_
  · intro e pc hp hbytes
    have hrange : 128 ≤ pc ∧ pc < 156 := by
      simp at hp
      omega
    exact slice_copy_scalar e base pc hrange.1 hrange.2 hbytes
  · intro pc hp
    have hlt : pc < 156 := by
      simp at hp
      omega
    simpa only [show (.ofNat 156 : Int64)=156 by rfl] using
      before_offset base 156 pc (by decide) hlt
  · intro e hf hcount hcopied
    simp only [runsWith,↓reduceIte]
    have hrcx : e.regs.rcx = d.regs.rcx :=
      UInt64.toBitVec_inj.mp (hf.reg .rcx (by simp))
    refine ⟨⟨hmeta.frame hf.memory htagOwned hsizeOwned,?_⟩,hf,hcount⟩
    intro i hi
    have h := hcopied i.toNat hi
    simpa only [hrcx,BitVec.ofNat_toNat,BitVec.setWidth_eq] using h

/-- The general saved-header loop copies at most sixteen bytes. -/
theorem slice_copy_prefix_bound (start len k remaining : Nat)
    (hcount : k+remaining = min len (16-start)) : 8*remaining+3 ≤ 131 := by
  have hmin := Nat.min_le_right len (16-start)
  omega

end Mochi.Machine.Mmap
