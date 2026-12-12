import MochiMmap.SliceZero
import MochiMmap.SliceReturnEngine
import MochiMmap.Spec

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem slice_zero_body (m : Mochi.Disk.Mmap) (i : Nat) :
    m.slice i 0 = ByteArray.empty := by
  simp [Mochi.Disk.Mmap.slice,ByteArray.extract_same]

/-- The actual mixed engine returns the existing zero-length Lean slice after
initializing its fresh allocation and restoring the complete caller frame. -/
theorem slice_vex_zero_correct (owned : BitVec 64 → Prop)
    (m : Mochi.Disk.Mmap) (i : Nat) (d caller : MachineData) (base stop : Int64)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec vexHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((base+90).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hzero : d.regs.rbp.toBitVec = 0#64)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hstack : SliceReturnStack d caller stop) :
    runsWith (stepLegacyVectorUsing fetchF) stop
      (ArrayReturn owned { caller with dmem := d.dmem } (m.slice i 0))
      16 ⟨d,base+58⟩ := by
  rw [slice_zero_body]
  exact slice_vex_zero_returns (stepLegacyVectorUsing fetchF) owned d caller base stop
    (fun _ _ _ _ => rfl)
    (fun e pc hp hbytes => slice_vex_setup_scalar e base pc hp hbytes)
    (fun e pc hp hbytes => slice_short_return_scalar e base pc hp hbytes)
    hcHeader hcSetup hcReturn hheaderOwned hsetupOwned hreturnOwned hstackOwned hdisjoint hs hzero
    oldCount oldTag oldWords hcount htag hwords hstack

/-- The actual mixed engine returns the existing zero-length Lean slice after
initializing its fresh allocation and restoring the complete caller frame. -/
theorem slice_legacy_zero_correct (owned : BitVec 64 → Prop)
    (m : Mochi.Disk.Mmap) (i : Nat) (d caller : MachineData) (base stop : Int64)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec legacyHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((base+89).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hdisjoint : ∀ p, owned p → ∀ j, j < 24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hzero : d.regs.rbp.toBitVec = 0#64)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hstack : SliceReturnStack d caller stop) :
    runsWith (stepLegacyVectorUsing fetchF) stop
      (ArrayReturn owned { caller with dmem := d.dmem } (m.slice i 0))
      16 ⟨d,base+58⟩ := by
  rw [slice_zero_body]
  exact slice_legacy_zero_returns (stepLegacyVectorUsing fetchF) owned d caller base stop
    (fun _ _ _ _ => rfl)
    (fun e pc hp hbytes => slice_legacy_setup_scalar e base pc hp hbytes)
    (fun e pc hp hbytes => slice_short_return_scalar e base pc hp hbytes)
    hcHeader hcSetup hcReturn hheaderOwned hsetupOwned hreturnOwned hstackOwned hdisjoint hs hzero
    oldCount oldTag oldWords hcount htag hwords hstack

end Mochi.Machine.Mmap
