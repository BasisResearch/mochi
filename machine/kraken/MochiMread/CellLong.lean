import MochiMread.CellCode
import MochiMread.Frame

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap
attribute [local irreducible] returns returnsWith

theorem cell_part_long_bad_returns (d : MachineData) (base stop : Int64)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (outside : ∀ offset : Nat, offset ∈ [10,18,22,25,32,34] → base+.ofNat offset ≠ stop)
    (bad : (d.regs.rax.toBitVec-8#64).toNat < (d.regs.rsi.toBitVec*8#64+16#64).toNat)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d 0) 6 ⟨d,base+10⟩ := by
  refine returns_step (outside 10 (by decide)) (cell_part_fetch_10 base code) ?_
  simp_mmap_at
  simp only [cell_index_address]
  refine returns_step (outside 18 (by decide)) (cell_part_fetch_18 base code) ?_
  simp_mmap_at
  refine returns_step (outside 22 (by decide)) (cell_part_fetch_22 base code) ?_
  simp_mmap_at
  refine returns_step (outside 25 (by decide)) (cell_part_fetch_25 base code) ?_
  simp_mmap_at
  have branchBad : (18446744073709551608+d.regs.rax.toNat)%18446744073709551616 <
      (d.regs.rsi.toNat*8+16)%18446744073709551616 := by
    simpa [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_mul] using bad
  simp only [branchBad,↓reduceIte,Effects.All]
  refine returns_step (outside 32 (by decide)) (cell_part_fetch_32 base code) ?_
  simp_mmap_at
  intro zeroFlag
  refine returns_step (outside 34 (by decide)) (cell_part_fetch_34 base code) ?_
  simp_mmap_at
  simp [returnWord,Effects.All,returns,U8Result]

theorem cell_part_long_good_returns (d : MachineData) (base stop helperPC : Int64) (payload : UInt64) (value : Int)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (helper : BytesAt d.dmem helperPC.toBitVec readWordBytes)
    (target : helperPC=base+Int64.ofInt (-16))
    (outside : ∀ offset : Nat, offset ∈ [10,18,22,25,27,30] → base+.ofNat offset ≠ stop)
    (helperOutside : helperPC ≠ stop ∧ helperPC+4 ≠ stop)
    (good : ¬ (d.regs.rax.toBitVec-8#64).toNat < (d.regs.rsi.toBitVec*8#64+16#64).toNat)
    (pointerWord : Mem.loadInt d.dmem d.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (readable : Mem.loadInt d.dmem (payload.toBitVec+(d.regs.rsi.toBitVec*8#64+16#64)) 8=some value)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d (UInt64.ofBitVec (BitVec.ofInt 64 value))) 8 ⟨d,base+10⟩ := by
  refine returns_step (outside 10 (by decide)) (cell_part_fetch_10 base code) ?_
  simp_mmap_at
  simp only [cell_index_address]
  refine returns_step (outside 18 (by decide)) (cell_part_fetch_18 base code) ?_
  simp_mmap_at
  refine returns_step (outside 22 (by decide)) (cell_part_fetch_22 base code) ?_
  simp_mmap_at
  refine returns_step (outside 25 (by decide)) (cell_part_fetch_25 base code) ?_
  simp_mmap_at
  have branchGood : ¬ (18446744073709551608+d.regs.rax.toNat)%18446744073709551616 <
      (d.regs.rsi.toNat*8+16)%18446744073709551616 := by
    simpa [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_mul] using good
  simp only [branchGood,↓reduceIte,Effects.All]
  refine returns_step (outside 27 (by decide)) (cell_part_fetch_27 base code) ?_
  simp_mmap_at
  simp only [pointerWord,Effects.All]
  have jump : fetch d.dmem (base+30)=some ⟨2,.branch none helperPC⟩ := by
    simpa only [←target] using cell_part_fetch_30 base code
  refine returns_step (outside 30 (by decide)) jump ?_
  simp_mmap_at
  apply read_word_frame_returns d
  · constructor <;> rfl
  · exact helper
  · exact helperOutside
  · change Mem.loadInt d.dmem (payload.toBitVec+(d.regs.rsi.toBitVec*8#64+16#64)) 8=some value
    exact readable
  · change Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt
    exact returnWord

theorem cell_part_long_good_frame_returns (before current : MachineData) (frame : WordFrame before current)
    (base stop helperPC : Int64) (payload : UInt64) (value : Int)
    (code : BytesAt current.dmem base.toBitVec cellPartBytes)
    (helper : BytesAt current.dmem helperPC.toBitVec readWordBytes)
    (target : helperPC=base+Int64.ofInt (-16))
    (outside : ∀ offset : Nat, offset ∈ [10,18,22,25,27,30] → base+.ofNat offset ≠ stop)
    (helperOutside : helperPC ≠ stop ∧ helperPC+4 ≠ stop)
    (good : ¬ (current.regs.rax.toBitVec-8#64).toNat < (current.regs.rsi.toBitVec*8#64+16#64).toNat)
    (pointerWord : Mem.loadInt current.dmem current.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (readable : Mem.loadInt current.dmem (payload.toBitVec+(current.regs.rsi.toBitVec*8#64+16#64)) 8=some value)
    (returnWord : Mem.loadInt current.dmem current.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result before (UInt64.ofBitVec (BitVec.ofInt 64 value))) 8 ⟨current,base+10⟩ := by
  have run : returnsWith fetch stop (U8Result current (UInt64.ofBitVec (BitVec.ofInt 64 value))) 8 ⟨current,base+10⟩ := by
    simpa only [returnsWith_base] using cell_part_long_good_returns current base stop helperPC payload value
      code helper target outside helperOutside good pointerWord readable returnWord
  have completed := returnsWith_post_mono (fun final returned => frame.result returned) run
  simpa only [returnsWith_base] using completed

theorem cell_part_valid_returns (d : MachineData) (base stop helperPC : Int64) (payload size : UInt64) (value : Int)
    (code : BytesAt d.dmem base.toBitVec cellPartBytes)
    (helper : BytesAt d.dmem helperPC.toBitVec readWordBytes)
    (target : helperPC=base+Int64.ofInt (-16))
    (outside : ∀ offset : Nat, offset ∈ [0,4,8,10,18,22,25,27,30] → base+.ofNat offset ≠ stop)
    (helperOutside : helperPC ≠ stop ∧ helperPC+4 ≠ stop)
    (sizeWord : Mem.loadInt d.dmem (d.regs.rdi.toBitVec+8#64) 8=some (size.toNat : Int))
    (long : 8 ≤ size.toNat)
    (good : ¬ (size.toBitVec-8#64).toNat < (d.regs.rsi.toBitVec*8#64+16#64).toNat)
    (pointerWord : Mem.loadInt d.dmem d.regs.rdi.toBitVec 8=some (payload.toNat : Int))
    (readable : Mem.loadInt d.dmem (payload.toBitVec+(d.regs.rsi.toBitVec*8#64+16#64)) 8=some value)
    (returnWord : Mem.loadInt d.dmem d.regs.rsp.toBitVec 8=some stop.toInt) :
    returns stop (U8Result d (UInt64.ofBitVec (BitVec.ofInt 64 value))) 11 ⟨d,base⟩ := by
  have start : base ≠ stop := by simpa using outside 0 (by decide)
  refine returns_step start (by simpa using cell_part_fetch_0 base code) ?_
  simp_mmap_at
  simp [sizeWord,Effects.All]
  refine returns_step (outside 4 (by decide)) (cell_part_fetch_4 base code) ?_
  simp_mmap_at
  refine returns_step (outside 8 (by decide)) (cell_part_fetch_8 base code) ?_
  simp_mmap_at
  have equal : size.toBitVec-7#64=0#64 ↔ size.toNat=7 := by
    constructor
    · intro word
      have number := congrArg (fun value : BitVec 64 => (value+7#64).toNat) word
      simpa [BitVec.sub_add_cancel] using number
    · intro number
      have word : size.toBitVec=7#64 := BitVec.eq_of_toNat_eq number
      simp [word]
  split
  · rename_i tooSmall
    rw [equal] at tooSmall
    omega
  · simp only [Effects.All]
    apply cell_part_long_good_frame_returns d (helperPC := helperPC) (payload := payload) (value := value)
    · constructor <;> rfl
    · exact code
    · exact helper
    · exact target
    · intro offset member
      apply outside offset
      simp at member ⊢
      omega
    · exact helperOutside
    · exact good
    · exact pointerWord
    · exact readable
    · exact returnWord

end Mochi.Machine.Mread
