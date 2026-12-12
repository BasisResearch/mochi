import MochiMmap.InitAddress
import MochiMmap.NearCall

namespace Mochi.Machine.Mmap
set_option maxRecDepth 8192
set_option maxHeartbeats 100000

/-- An ordinary full-width RAX store has the exact pinned RAM update. -/
theorem mov64_rax_all_ram (d : MachineData) (pc : Int64) (size : Nat)
    (address : AddrExpr) (target : BitVec 64) (old : Int) (post : MachineState → Prop)
    (haddress : @AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩ address d.regs
      ⟨pc,pc+.ofNat size⟩ = target)
    (hslot : Mem.loadInt d.dmem target 8 = some old) :
    (instruction ⟨size,regular .W64
      (.mov (.mem address) (.regOrMem (.reg (.low .rax .W64))))⟩ ⟨d,pc⟩).All post =
      post ⟨{ d with dmem := Mem.storeInt d.dmem target 8 d.regs.rax.toBitVec.toInt },pc+.ofNat size⟩ := by
  simp only [instruction,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
    MachineData.set,MachineData.store,Reg64s.get_low_W64,Reg64s.get64,
    haddress,hslot,Effects.All,Width.bytes,BitVec.setWidth_eq]

/-- A full-word RAM store reconstructs every bit as an unsigned word. -/
theorem load_stored_u64 (mem : DataMem) (address : BitVec 64) (value : BitVec 64) :
    Mem.loadInt (Mem.storeInt mem address 8 value.toInt) address 8 = some value.toNat := by
  rw [Mem.loadInt_storeInt mem address 8 value.toInt (by decide),ofBytes_toBytes]
  have h := BitVec.toInt_emod_two_pow value
  change some (value.toInt % 2^64) = some (value.toNat : Int)
  exact congrArg some h

end Mochi.Machine.Mmap
