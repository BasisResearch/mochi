import MochiMmap.InitAddress
import MochiMmap.RipCode
import MochiMmap.Executor

namespace Mochi.Machine.Mmap

def canaryLoadBytes : List UInt8 := [0x64,0x48,0x8b,0x2c,0x25,0x28,0,0,0]
def canarySubBytes : List UInt8 := [0x64,0x48,0x2b,0x14,0x25,0x28,0,0,0]

/-- Linear address of the Linux thread's stack-canary word. The supplied FS
base is stable for the duration of this thread's constructor call. -/
def canaryAddress (fsBase : BitVec 64) : AddrExpr :=
  ⟨none,none,.int64 (Int64.ofBitVec (fsBase+40#64))⟩

theorem canary_address (fsBase : BitVec 64) (regs : Reg64s) (p : Std.Rco Int64) :
    @AddrExpr.interp ⟨fun _ => -1⟩ ⟨.W64⟩ (canaryAddress fsBase) regs p =
      fsBase+40#64 := by
  change BitVec.ofInt 64 (0+0+(Int64.ofBitVec (fsBase+40#64)).toInt) = _
  simpa only [Int.zero_add,Int64.toInt_ofBitVec] using BitVec.ofInt_toInt (x := fsBase+40#64)

namespace Encoding

/-- The two segment-override forms emitted in the Linux constructor are
translated to the existing scalar effects at their exact linear address. -/
def canaryRaw (fsBase : BitVec 64) (bytes : List UInt8) : Option (Decoded × List UInt8) :=
  match bytes with
  | 0x64::0x48::0x8b::0x2c::0x25::0x28::0::0::0::tail =>
      some (⟨9,plain .W64 (.mov (.reg (.low .rbp .W64))
        (.regOrMem (.mem (canaryAddress fsBase))))⟩,tail)
  | 0x64::0x48::0x2b::0x14::0x25::0x28::0::0::0::tail =>
      some (⟨9,plain .W64 (.sub (.reg (.low .rdx .W64))
        (.regOrMem (.mem (canaryAddress fsBase))))⟩,tail)
  | _ => none

/-- Existing successful scalar decodes are preserved verbatim. -/
def decodeG (fsBase : BitVec 64) (pc : Int64) (bytes : List UInt8) :
    Option (Decoded × List UInt8) :=
  match decodeF pc bytes with
  | some result => some result
  | none => canaryRaw fsBase bytes

theorem decodeG_eq_of_some {fsBase : BitVec 64} {pc : Int64}
    {bytes tail : List UInt8} {d : Decoded}
    (h : decodeF pc bytes = some (d,tail)) :
    decodeG fsBase pc bytes = some (d,tail) := by
  simp only [decodeG,h]

theorem canary_load_decodes (fsBase : BitVec 64) (pc : Int64) :
    decodeG fsBase pc [0x64,0x48,0x8b,0x2c,0x25,0x28,0,0,0] =
      some (⟨9,plain .W64 (.mov (.reg (.low .rbp .W64))
        (.regOrMem (.mem (canaryAddress fsBase))))⟩,[]) := by rfl

theorem canary_sub_decodes (fsBase : BitVec 64) (pc : Int64) :
    decodeG fsBase pc [0x64,0x48,0x2b,0x14,0x25,0x28,0,0,0] =
      some (⟨9,plain .W64 (.sub (.reg (.low .rdx .W64))
        (.regOrMem (.mem (canaryAddress fsBase))))⟩,[]) := by rfl

end Encoding

def fetchG (fsBase : BitVec 64) (mem : DataMem) (pc : Int64) : Option Encoding.Decoded :=
  fetchWith (Encoding.decodeG fsBase) mem pc

theorem canary_load_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec [0x64,0x48,0x8b,0x2c,0x25,0x28,0,0,0]) :
    fetchG fsBase mem pc = some ⟨9,Encoding.plain .W64
      (.mov (.reg (.low .rbp .W64)) (.regOrMem (.mem (canaryAddress fsBase))))⟩ := by
  have hf : fetchAuxWith (Encoding.decodeG fsBase)
      (fun i => ([0x64,0x48,0x8b,0x2c,0x25,0x28,0,0,0].drop 0)[i]?)
      (pc+0) 15 [] = some ⟨9,Encoding.plain .W64
        (.mov (.reg (.low .rbp .W64)) (.regOrMem (.mem (canaryAddress fsBase))))⟩ := by rfl
  simpa only [fetchG,show Int64.ofNat 0 = 0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 0 (by simp) hf

theorem canary_sub_fetch (fsBase : BitVec 64) {mem : DataMem} (pc : Int64)
    (hc : BytesAt mem pc.toBitVec [0x64,0x48,0x2b,0x14,0x25,0x28,0,0,0]) :
    fetchG fsBase mem pc = some ⟨9,Encoding.plain .W64
      (.sub (.reg (.low .rdx .W64)) (.regOrMem (.mem (canaryAddress fsBase))))⟩ := by
  have hf : fetchAuxWith (Encoding.decodeG fsBase)
      (fun i => ([0x64,0x48,0x2b,0x14,0x25,0x28,0,0,0].drop 0)[i]?)
      (pc+0) 15 [] = some ⟨9,Encoding.plain .W64
        (.sub (.reg (.low .rdx .W64)) (.regOrMem (.mem (canaryAddress fsBase))))⟩ := by rfl
  simpa only [fetchG,show Int64.ofNat 0 = 0 by rfl,Int64.add_zero] using
    fetchWith_of_loaded_at (Encoding.decodeG fsBase) hc 0 (by simp) hf

theorem canary_load_all (fsBase : BitVec 64) (d : MachineData) (pc : Int64)
    (word : Int) (post : MachineState → Prop)
    (hword : Mem.loadInt d.dmem (fsBase+40#64) 8 = some word) :
    (instruction ⟨9,Encoding.plain .W64 (.mov (.reg (.low .rbp .W64))
      (.regOrMem (.mem (canaryAddress fsBase))))⟩ ⟨d,pc⟩).All post =
    post ⟨d.setReg (.low .rbp .W64) (BitVec.ofInt 64 word),pc+9⟩ := by
  simp only [Encoding.plain,instruction,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
    MachineData.load,canary_address,hword,Effects.All,Width.bytes,MachineData.set,BitVec.setWidth_eq]
  rfl

theorem canary_sub_equal_all (fsBase : BitVec 64) (d : MachineData) (pc : Int64)
    (word : Int) (post : MachineState → Prop)
    (hword : Mem.loadInt d.dmem (fsBase+40#64) 8 = some word)
    (hsaved : d.regs.rdx.toBitVec = BitVec.ofInt 64 word) :
    (instruction ⟨9,Encoding.plain .W64 (.sub (.reg (.low .rdx .W64))
      (.regOrMem (.mem (canaryAddress fsBase))))⟩ ⟨d,pc⟩).All post =
    post ⟨{ d with
      regs := { d.regs with rdx := 0 }
      status := ⟨false,true,false,true,false,false⟩ },pc+9⟩ := by
  simp only [Encoding.plain,instruction,Instr.interp,Operation.interp,Operand.interp,RegOrMem.interp,
    MachineData.load,canary_address,hword,Effects.All,Width.bytes,MachineData.set,BitVec.setWidth_eq,
    Reg64s.get_low_W64,Reg64s.get64,hsaved,BitVec.sub_self]
  simp [StatusFlags.from_result,MachineData.setReg,Reg64s.set64,BitVec.cpop_,
    BitVec.cpopNatRec_]
  rfl

/-- Fetching the quoted TLS load establishes the exact next machine state. -/
theorem canary_load_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (word : Int) (fuel : Nat)
    (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec canaryLoadBytes)
    (hne : pc ≠ stop)
    (hword : Mem.loadInt d.dmem (fsBase+40#64) 8 = some word)
    (cont : runsWith execute stop post fuel
      ⟨d.setReg (.low .rbp .W64) (BitVec.ofInt 64 word),pc+9⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hne (canary_load_fetch fsBase pc hc) ?_
  rw [canary_load_all fsBase d pc word _ hword]
  exact cont

/-- A saved canary equal to the live TLS word makes the real SUB set ZF. -/
theorem canary_equal_loaded (execute : MachineState → Effects) (fsBase : BitVec 64)
    (d : MachineData) (pc stop : Int64) (word : Int) (fuel : Nat)
    (post : MachineState → Prop)
    (hcode : execute ⟨d,pc⟩ = stepWith (fetchG fsBase) ⟨d,pc⟩)
    (hc : BytesAt d.dmem pc.toBitVec canarySubBytes)
    (hne : pc ≠ stop)
    (hword : Mem.loadInt d.dmem (fsBase+40#64) 8 = some word)
    (hsaved : d.regs.rdx.toBitVec = BitVec.ofInt 64 word)
    (cont : runsWith execute stop post fuel
      ⟨{ d with
        regs := { d.regs with rdx := 0 }
        status := ⟨false,true,false,true,false,false⟩ },pc+9⟩) :
    runsWith execute stop post (fuel+1) ⟨d,pc⟩ := by
  refine runsWith_step hcode hne (canary_sub_fetch fsBase pc hc) ?_
  rw [canary_sub_equal_all fsBase d pc word _ hword hsaved]
  exact cont

end Mochi.Machine.Mmap
