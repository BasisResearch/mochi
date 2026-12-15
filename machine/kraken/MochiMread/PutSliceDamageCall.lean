import MochiMread.PutSlicePrologue

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- The actual five-byte diagnostic CALL pushes its linked native return address. -/
theorem put_slice_call_832_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (outside : base+832≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+837),base-1104⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+832⟩ := by
  have callCode : BytesAt data.dmem (base+832).toBitVec [0xe8,0x6b,0xf8,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerPutSliceBytes [0xe8,0x6b,0xf8,0xff,0xff]
      832 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (832 : Int64).toBitVec=832#64 by rfl]
      using fragment
  have fetched := put_slice_scalar_fetch_832 _ base code
  have standard := rel32_call_fetchF (base+832) 0x6b 0xf8 0xff 0xff callCode
  refine near_call_continue execute data (base+832) (base-1104) stop 0x6b 0xf8 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+832) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-1104=base+(-1104)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (832+5 : Int64)=837 by rfl] using resume

/-- Every native slice instruction differs from its backward diagnostic entry. -/
theorem put_slice_damage_outside (base : Int64) (offset : Nat) (bounded : offset<837) :
    base+Int64.ofNat offset≠base-1104 := by
  intro same
  have bits := congrArg Int64.toBitVec same
  change base.toBitVec+BitVec.ofNat 64 offset=base.toBitVec-1104#64 at bits
  rw [BitVec.sub_eq_add_neg] at bits
  have equal := (BitVec.add_right_inj base.toBitVec).mp bits
  have values := congrArg BitVec.toNat equal
  change offset%2^64=18446744073709550512 at values
  rw [Nat.mod_eq_of_lt (by omega)] at values
  omega

end Mochi.Machine.Mread
