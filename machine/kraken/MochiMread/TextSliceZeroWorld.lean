import MochiMread.TextSliceChunksWorld
import MochiMread.PutSliceZeroWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem text_slice_zero_world (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (counter : UInt64) (bytes output : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceZeroInputs owned data base stop counter) (sizeEq : bytes.size=data.regs.rsi.toNat) :
    Eventually textMachine (fun final => final.cpu.pc=stop ∧
      ((Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
        (Except.ok (),output) ∧ ByteReturn owned data counter.toUInt8 final.cpu ∧ final.cpu.data.zmms=data.zmms) ∧
      final.world=⟨initial,none⟩) ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  text_cpu_block_world _ _ 27 _ ⟨initial,none⟩ rfl
    (text_error_cpu_runs _ _ 27 _
      (put_slice_zero_refines_exec owned data base stop counter bytes output inputs sizeEq))

theorem text_slice_zero_safe (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (counter : UInt64) (bytes output : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceZeroInputs owned data base stop counter) (sizeEq : bytes.size=data.regs.rsi.toNat) :
    ∀ steps, safePrefix textMachine (fun final => final.cpu.pc=stop ∧
      ((Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
        (Except.ok (),output) ∧ ByteReturn owned data counter.toUInt8 final.cpu ∧ final.cpu.data.zmms=data.zmms) ∧
      final.world=⟨initial,none⟩) steps ⟨⟨data,base⟩,⟨initial,none⟩⟩ :=
  eventually_safe_prefixes (text_slice_zero_world owned data base stop counter bytes output initial inputs sizeEq)

theorem text_slice_zero_witness (owned : BitVec 64 → Prop) (data : MachineData) (base stop : Int64)
    (counter : UInt64) (bytes output : ByteArray) (initial : OutputWorld)
    (inputs : PutSliceZeroInputs owned data base stop counter) (sizeEq : bytes.size=data.regs.rsi.toNat) :
    ∃ final : WorldState ProcessWorld, (fun final : WorldState ProcessWorld => final.cpu.pc=stop ∧
      ((Mochi.Disk.R2.Read.putSlice bytes data.regs.rdx.toNat data.regs.rcx.toNat).run output=
        (Except.ok (),output) ∧ ByteReturn owned data counter.toUInt8 final.cpu ∧ final.cpu.data.zmms=data.zmms) ∧
      final.world=⟨initial,none⟩) final :=
  text_eventually_witness _ _ (text_slice_zero_world owned data base stop counter bytes output initial inputs sizeEq)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_slice_zero_world
#print axioms Mochi.Machine.Mread.text_slice_zero_safe
#print axioms Mochi.Machine.Mread.text_slice_zero_witness
