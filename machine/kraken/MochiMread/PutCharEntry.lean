import MochiMread.PutCharCode

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual entry reads the count, retains the character and selects the full-buffer branch. -/
theorem put_char_entry_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (length : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putCharBytes)
    (outside : ∀ offset : Nat, offset ∈ [0,7,10,17] → base+.ofNat offset ≠ stop)
    (count : Mem.loadInt data.dmem (base+2121184).toBitVec 8=some (length.toNat : Int))
    (resume : ∀ current : MachineData, current.dmem=data.dmem → current.zmms=data.zmms →
      current.regs=
        {data.regs with
          rdx := length
          r9 := UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 data.regs.rdi.toBitVec))} →
      runsWith execute stop post fuel
        ⟨current,base+(if length=65536 then 48 else 19)⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base⟩ := by
  refine runsWith_reader_scalar_step executor (by simpa using outside 0 (by decide))
    (put_char_fetch_0 data.dmem base code) ?_
  simp_mmap_at
  have address : base.toBitVec+7#64+2121177#64=(base+2121184).toBitVec := by
    simp only [Int64.toBitVec_add,show (2121184 : Int64).toBitVec=2121184#64 by rfl,BitVec.add_assoc]
    rfl
  rw [address]
  simp only [count,Effects.All]
  have native : BitVec.ofInt 64 (length.toNat : Int)=length.toBitVec := by simp
  rw [native]
  refine runsWith_reader_scalar_step executor (outside 7 (by decide))
    (put_char_fetch_7 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 10 (by decide))
    (put_char_fetch_10 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 17 (by decide))
    (put_char_fetch_17 data.dmem base code) ?_
  simp_mmap_at
  have equal : (length.toBitVec-65536#64=0#64) ↔ length=65536 := by
    rw [bv_sub_zero_nat]
    exact UInt64.toNat_inj
  have low : data.regs.rdi.toBitVec.take 32=BitVec.setWidth 32 data.regs.rdi.toBitVec :=
    (BitVec.setWidth_eq_extractLsb' (by decide)).symm
  simp only [equal,low]
  by_cases full : length=65536
  · rw [if_pos full]
    simp only [Effects.All]
    have next := resume
    rw [if_pos full] at next
    exact next _ rfl rfl rfl
  · rw [if_neg full]
    simp only [Effects.All]
    have next := resume
    rw [if_neg full] at next
    exact next _ rfl rfl rfl

end Mochi.Machine.Mread.Syscall
