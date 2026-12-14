import MochiMread.StringPrefix
import MochiMmap.Lea

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
attribute [local irreducible] runsWith

/-- Four real instructions prepare the current count, buffer and stdout descriptor. -/
theorem put_string_prepare_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (length : UInt64) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec putStringBytes)
    (outside : ∀ offset : Nat, offset ∈ [12,19,26,31] → base+.ofNat offset ≠ stop)
    (count : Mem.loadInt data.dmem (base+2121616).toBitVec 8=some (length.toNat : Int))
    (resume : runsWith execute stop post fuel
      ⟨{ data with
          regs := {data.regs with rdx := length,r10 := UInt64.ofBitVec (base+2121648).toBitVec,rdi := 1} },base+79⟩) :
    runsWith execute stop post (fuel+4) ⟨data,base+12⟩ := by
  refine runsWith_reader_scalar_step executor (outside 12 (by decide))
    (put_string_fetch_12 data.dmem base code) ?_
  simp_mmap_at
  have countAddress : base.toBitVec+12#64+7#64+2121597#64=(base+2121616).toBitVec := by
    simp only [Int64.toBitVec_add,show (2121616 : Int64).toBitVec=2121616#64 by rfl,BitVec.add_assoc]
    rfl
  rw [countAddress]
  simp only [count,Effects.All]
  have native : BitVec.ofInt 64 (length.toNat : Int)=length.toBitVec := by simp
  rw [native]
  refine runsWith_reader_scalar_step executor (outside 19 (by decide))
    (put_string_fetch_19 data.dmem base code) ?_
  rw [lea64_all]
  simp only [rip_address,MachineData.setReg,Reg64s.set_low_W64,Reg64s.set64,Int64.add_assoc]
  refine runsWith_reader_scalar_step executor (outside 26 (by decide))
    (put_string_fetch_26 data.dmem base code) ?_
  simp_mmap_at
  refine runsWith_reader_scalar_step executor (outside 31 (by decide))
    (put_string_fetch_31 data.dmem base code) ?_
  simp_mmap_at
  exact resume

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_prepare_exec
