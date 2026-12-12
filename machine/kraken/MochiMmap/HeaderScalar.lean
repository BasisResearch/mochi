import MochiMmap.HeaderScalarFetch
import MochiMmap.EqClamp

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem header_count_effect (d : MachineData) (pc : Int64) (oldWord : Int)
    (hslot : Mem.loadInt d.dmem d.regs.rax.toBitVec 4 = some oldWord) :
    (instruction ⟨6,.instruction (.regular .W64 .W32
      (.mov (.mem (memory .rax 0)) (.imm (.int64 1))))⟩ ⟨d,pc⟩).All
      (fun t => t.data = { d with dmem := Mem.storeInt d.dmem d.regs.rax.toBitVec 4 1 } ∧ t.pc = pc+6) := by
  simp [instruction,Instr.interp,Operation.interp,Operand.interp,MachineData.set,MachineData.store,
    base_address,Reg64s.get64,ConstExpr.interp,Effects.All,hslot]

theorem header_pointer_effect (d : MachineData) (pc : Int64) :
    (instruction ⟨3,.instruction (.regular .W64 .W64
      (.mov (.reg (.low .rcx .W64)) (.regOrMem (.reg (.low .rax .W64)))))⟩ ⟨d,pc⟩).All
      (fun t => t.data = { d with regs := { d.regs with rcx := d.regs.rax } } ∧ t.pc = pc+3) := by
  simp_mmap

theorem header_tag_value_effect (d : MachineData) (pc : Int64) :
    (instruction ⟨5,.instruction (.regular .W64 .W32
      (.mov (.reg (.low .rax .W32)) (.imm (.int64 4294965249))))⟩ ⟨d,pc⟩).All
      (fun t => t.data = { d with regs := { d.regs with rax := 4294965249 } } ∧ t.pc = pc+5) := by
  simp_mmap

theorem header_tag_store_effect (d : MachineData) (pc : Int64) (oldWord : Int)
    (hslot : Mem.loadInt d.dmem (d.regs.rcx.toBitVec+6#64) 2 = some oldWord)
    (hvalue : d.regs.rax.toBitVec.take 16 = 0xf801#16) :
    (instruction ⟨4,.instruction (.regular .W64 .W16
      (.mov (.mem (memory .rcx 6)) (.regOrMem (.reg (.low .rax .W16)))))⟩ ⟨d,pc⟩).All
      (fun t => t.data = { d with dmem := Mem.storeInt d.dmem (d.regs.rcx.toBitVec+6#64) 2 0xf801 } ∧
        t.pc = pc+4) := by
  simp [instruction,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
    MachineData.set,MachineData.store,base_address,Reg64s.get_low_W16,Reg64s.get64,
    Effects.All,hslot,hvalue]
  rfl

end Mochi.Machine.Mmap
