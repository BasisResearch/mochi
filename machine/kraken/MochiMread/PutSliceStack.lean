import MochiMread.PutSliceGuards

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

/-- Exact native saves of R13, R12, RBP and RBX before either slice guard. -/
def putSlicePrologueData (data : MachineData) : MachineData :=
  pushedData (pushedData (pushedData (pushedData data .r13) .r12) .rbp) .rbx

theorem put_slice_prologue_registers (data : MachineData) :
    (putSlicePrologueData data).regs={data.regs with rsp := data.regs.rsp-8-8-8-8} := by rfl

theorem put_slice_prologue_vectors (data : MachineData) :
    (putSlicePrologueData data).zmms=data.zmms := by rfl

/-- A native PUSH leaves every later relative stack word readable at its original address. -/
theorem put_slice_push_lower_relative (data : MachineData) (source : Reg64) (offset : Nat)
    (lower : 8≤offset) (upper : offset+8≤64) :
    Mem.loadInt (pushedData data source).dmem
      ((pushedData data source).regs.rsp.toBitVec-BitVec.ofNat 64 offset) 8=
    Mem.loadInt data.dmem (data.regs.rsp.toBitVec-BitVec.ofNat 64 (offset+8)) 8 := by
  have address : (pushedData data source).regs.rsp.toBitVec-BitVec.ofNat 64 offset=
      data.regs.rsp.toBitVec-BitVec.ofNat 64 (offset+8) := by
    change data.regs.rsp.toBitVec-8#64-BitVec.ofNat 64 offset=_
    rw [BitVec.sub_sub,BitVec.ofNat_add]
    rw [BitVec.add_comm (8#64)]
  rw [address]
  exact pushedData_lower_slot data source (offset+8) (by omega) upper

/-- All four real saves retain selected original bytes outside their own stack windows. -/
theorem put_slice_prologue_frame (owned : BitVec 64 → Prop) (data : MachineData)
    (separate : ∀ p, owned p → ∀ offset : Nat, offset ∈ [8,16,24,32] →
      ∀ i, i<8 → p≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 i) :
    ∀ p, owned p → (putSlicePrologueData data).dmem.get? p=data.dmem.get? p := by
  let first := pushedData data .r13
  let second := pushedData first .r12
  let third := pushedData second .rbp
  have firstFrame := pushedData_protected owned data .r13 (by
    intro p member i bounded
    exact separate p member 8 (by decide) i bounded)
  have secondFrame := pushedData_protected owned first .r12 (by
    intro p member i bounded
    simpa only [first,pushedData,Reg64s.get64,Reg64s.set64,BitVec.sub_sub,
      show 8#64+8#64=16#64 by rfl,show 16#64+8#64=24#64 by rfl,
      show 24#64+8#64=32#64 by rfl]
      using separate p member 16 (by decide) i bounded)
  have thirdFrame := pushedData_protected owned second .rbp (by
    intro p member i bounded
    simpa only [second,first,pushedData,Reg64s.get64,Reg64s.set64,BitVec.sub_sub,
      show 8#64+8#64=16#64 by rfl,show 16#64+8#64=24#64 by rfl,
      show 24#64+8#64=32#64 by rfl]
      using separate p member 24 (by decide) i bounded)
  have fourthFrame := pushedData_protected owned third .rbx (by
    intro p member i bounded
    simpa only [third,second,first,pushedData,Reg64s.get64,Reg64s.set64,BitVec.sub_sub,
      show 8#64+8#64=16#64 by rfl,show 16#64+8#64=24#64 by rfl,
      show 24#64+8#64=32#64 by rfl]
      using separate p member 32 (by decide) i bounded)
  intro p member
  exact (fourthFrame p member).trans ((thirdFrame p member).trans
    ((secondFrame p member).trans (firstFrame p member)))

end Mochi.Machine.Mread
