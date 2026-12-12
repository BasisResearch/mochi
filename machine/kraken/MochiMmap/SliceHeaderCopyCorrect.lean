import MochiMmap.SliceHeaderCopy

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The actual mixed engine returns the exact nonempty saved-header slice
with a complete scalar-array header and restored caller frame. -/
theorem slice_vex_header_copy_correct
    (owned : BitVec 64 → Prop) (d caller : MachineData) (base stop : Int64) (start : Nat) (B : ByteArray)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec vexHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+90).toBitVec sliceVexSetupBytes)
    (hcLoop : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < vexHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceVexSetupBytes.length → owned ((base+90).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < B.size → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64))
    (hfresh : ∀ p, owned p → ∀ j, j < B.size+24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hbound : start+B.size ≤ 16) (hnonempty : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hsize : B.size = d.regs.rbp.toNat)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hread : ∀ j, j < B.size → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hwrite : ∀ j, j < B.size → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rax.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some old)
    (hstack : SliceReturnStack d caller stop) :
    runsWith (stepLegacyVectorUsing fetchF) stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size)
      (21+8*B.size) ⟨d,base+58⟩ := by
  exact slice_vex_header_copy_returns (stepLegacyVectorUsing fetchF) owned d caller base stop start B
    (fun _ _ _ _ => rfl)
    (fun e pc hp hbytes => slice_vex_setup_scalar e base pc hp hbytes)
    (fun e pc hp hbytes => slice_copy_scalar e base pc
      (by simp at hp; omega) (by simp at hp; omega) hbytes)
    (fun e pc hp hbytes => slice_short_return_scalar e base pc hp hbytes)
    hcHeader hcSetup hcLoop hcReturn hheaderOwned hsetupOwned hloopOwned hreturnOwned
    hstackOwned hsourceOwned hfresh hs hbound hnonempty hstart hsize hcounter
    oldCount oldTag oldWords hcount htag hwords hread hwrite hstack

/-- The actual mixed engine returns the exact nonempty saved-header slice
with a complete scalar-array header and restored caller frame. -/
theorem slice_legacy_header_copy_correct
    (owned : BitVec 64 → Prop) (d caller : MachineData) (base stop : Int64) (start : Nat) (B : ByteArray)
    (hcHeader : BytesAt d.dmem (base+58).toBitVec legacyHeaderBytes)
    (hcSetup : BytesAt d.dmem (base+89).toBitVec sliceLegacySetupBytes)
    (hcLoop : BytesAt d.dmem (base+128).toBitVec sliceCopyLoopBytes)
    (hcReturn : BytesAt d.dmem (base+156).toBitVec sliceShortReturnBytes)
    (hheaderOwned : ∀ j, j < legacyHeaderBytes.length → owned ((base+58).toBitVec+BitVec.ofNat 64 j))
    (hsetupOwned : ∀ j, j < sliceLegacySetupBytes.length → owned ((base+89).toBitVec+BitVec.ofNat 64 j))
    (hloopOwned : ∀ j, j < sliceCopyLoopBytes.length → owned ((base+128).toBitVec+BitVec.ofNat 64 j))
    (hreturnOwned : ∀ j, j < sliceShortReturnBytes.length → owned ((base+156).toBitVec+BitVec.ofNat 64 j))
    (hstackOwned : ∀ offset : Nat, offset ∈ [24,32,40,48,56] → ∀ j, j < 8 →
      owned (d.regs.rsp.toBitVec+BitVec.ofNat 64 offset+BitVec.ofNat 64 j))
    (hsourceOwned : ∀ j, j < B.size → owned (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64))
    (hfresh : ∀ p, owned p → ∀ j, j < B.size+24 → p ≠ d.regs.rax.toBitVec+BitVec.ofNat 64 j)
    (hs : ∀ pc : Nat, pc < 170 → base+.ofNat pc ≠ stop)
    (hbound : start+B.size ≤ 16) (hnonempty : 0 < B.size)
    (hstart : d.regs.r12.toNat = start) (hsize : B.size = d.regs.rbp.toNat)
    (hcounter : d.regs.rbx.toBitVec.take 8 = 0#8)
    (oldCount oldTag oldWords : Int)
    (hcount : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldCount)
    (htag : Mem.loadInt d.dmem (d.regs.rax.toBitVec+6#64) 2 = some oldTag)
    (hwords : Mem.loadInt d.dmem (d.regs.rax.toBitVec+8#64) 16 = some oldWords)
    (hread : ∀ j, j < B.size → Mem.loadInt d.dmem
      (d.regs.r13.toBitVec+BitVec.ofNat 64 (start+j)+16#64) 1 = some (B[j]?.getD 0).toNat)
    (hwrite : ∀ j, j < B.size → ∃ old : Int, Mem.loadInt d.dmem
      (d.regs.rax.toBitVec+BitVec.ofNat 64 j+24#64) 1 = some old)
    (hstack : SliceReturnStack d caller stop) :
    runsWith (stepLegacyVectorUsing fetchF) stop
      (fun t => ArrayReturn owned { caller with dmem := d.dmem } B t ∧
        Mem.loadInt t.data.dmem t.data.regs.rax.toBitVec 4 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+6#64) 1 = some 1 ∧
        Mem.loadInt t.data.dmem (t.data.regs.rax.toBitVec+16#64) 8 = some B.size)
      (21+8*B.size) ⟨d,base+58⟩ := by
  exact slice_legacy_header_copy_returns (stepLegacyVectorUsing fetchF) owned d caller base stop start B
    (fun _ _ _ _ => rfl)
    (fun e pc hp hbytes => slice_legacy_setup_scalar e base pc hp hbytes)
    (fun e pc hp hbytes => slice_copy_scalar e base pc
      (by simp at hp; omega) (by simp at hp; omega) hbytes)
    (fun e pc hp hbytes => slice_short_return_scalar e base pc hp hbytes)
    hcHeader hcSetup hcLoop hcReturn hheaderOwned hsetupOwned hloopOwned hreturnOwned
    hstackOwned hsourceOwned hfresh hs hbound hnonempty hstart hsize hcounter
    oldCount oldTag oldWords hcount htag hwords hread hwrite hstack

end Mochi.Machine.Mmap
