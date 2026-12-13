import MochiMmap.DecodeErrorIO

namespace Mochi.Machine.Mmap

/-- The actual open error route retains the complete decoded IO return. -/
structure OpenErrorIOInputs
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    where
  callPC : Int64
  hpath : execute ⟨d,pc⟩=stepWith (fetchG fsBase) ⟨d,pc⟩
  hjump : execute ⟨decodeErrorPathData d,pc+3⟩=stepWith (fetchG fsBase) ⟨decodeErrorPathData d,pc+3⟩
  hcPath : BytesAt d.dmem pc.toBitVec errorPathBytes
  hcJump : BytesAt d.dmem (pc+3).toBitVec openErrorJumpBytes
  hsPath : pc ≠ stop
  hsJump : pc+3 ≠ stop
  target : callPC=(pc+3)-94
  decoder : DecodeErrorIOInputs execute owned large fsBase (decodeErrorPathData d) caller callPC stop rep number path

theorem OpenErrorIOInputs.complete
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (inputs : OpenErrorIOInputs execute owned large fsBase d caller pc stop rep number path) :
    runsWith execute stop
      (fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧
        rep final.data.dmem value number path) 24 ⟨d,pc⟩ := by
  apply open_error_route_loaded execute fsBase d pc stop 22 _
    inputs.hpath inputs.hjump inputs.hcPath inputs.hcJump
    inputs.hsPath inputs.hsJump
  rw [←inputs.target]
  exact inputs.decoder.complete execute owned large fsBase (decodeErrorPathData d) caller inputs.callPC stop rep number path

/-- The actual mmap error route retains the complete decoded IO return. -/
structure MmapErrorIOInputs
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    where
  callPC : Int64
  hargs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec decodeErrorArgsBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  hjump : execute ⟨decodeErrorArgsData d,pc+6⟩=stepWith (fetchG fsBase) ⟨decodeErrorArgsData d,pc+6⟩
  hcArgs : BytesAt d.dmem pc.toBitVec decodeErrorArgsBytes
  hcJump : BytesAt d.dmem (pc+6).toBitVec mmapErrorJumpBytes
  hsArgs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop
  hsJump : pc+6 ≠ stop
  target : callPC=(pc+6)-222
  decoder : DecodeErrorIOInputs execute owned large fsBase (decodeErrorArgsData d) caller callPC stop rep number path

theorem MmapErrorIOInputs.complete
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (number : UInt32) (path : UInt64)
    (inputs : MmapErrorIOInputs execute owned large fsBase d caller pc stop rep number path) :
    runsWith execute stop
      (fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧
        rep final.data.dmem value number path) 25 ⟨d,pc⟩ := by
  apply mmap_error_route_loaded execute fsBase d pc stop 22 _
    inputs.hargs inputs.hjump inputs.hcArgs inputs.hcJump
    inputs.hsArgs inputs.hsJump
  rw [←inputs.target]
  exact inputs.decoder.complete execute owned large fsBase (decodeErrorArgsData d) caller inputs.callPC stop rep number path

/-- The actual nomemory error route retains the complete decoded IO return. -/
structure NoMemoryErrorIOInputs
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    where
  callPC : Int64
  hargs : ∀ e : MachineData, ∀ off : Nat, off ∈ [0,3] →
      BytesAt e.dmem pc.toBitVec noMemoryArgsBytes →
      execute ⟨e,pc+.ofNat off⟩=stepWith (fetchG fsBase) ⟨e,pc+.ofNat off⟩
  hjump : execute ⟨noMemoryArgsData d,pc+8⟩=stepWith (fetchG fsBase) ⟨noMemoryArgsData d,pc+8⟩
  hcArgs : BytesAt d.dmem pc.toBitVec noMemoryArgsBytes
  hcJump : BytesAt d.dmem (pc+8).toBitVec noMemoryErrorJumpBytes
  hsArgs : ∀ off : Nat, off ∈ [0,3] → pc+.ofNat off ≠ stop
  hsJump : pc+8 ≠ stop
  target : callPC=(pc+8)-276
  decoder : DecodeErrorIOInputs execute owned large fsBase (noMemoryArgsData d) caller callPC stop rep 12 path

theorem NoMemoryErrorIOInputs.complete
    (execute : MachineState → Effects) (owned : BitVec 64 → Prop)
    (large : Bool) (fsBase : BitVec 64) (d caller : MachineData) (pc stop : Int64)
    (rep : DataMem → UInt64 → UInt32 → UInt64 → Prop) (path : UInt64)
    (inputs : NoMemoryErrorIOInputs execute owned large fsBase d caller pc stop rep path) :
    runsWith execute stop
      (fun final => ∃ value, IOObjectReturn owned d.dmem caller true value final ∧
        rep final.data.dmem value 12 path) 25 ⟨d,pc⟩ := by
  apply no_memory_error_route_loaded execute fsBase d pc stop 22 _
    inputs.hargs inputs.hjump inputs.hcArgs inputs.hcJump
    inputs.hsArgs inputs.hsJump
  rw [←inputs.target]
  exact inputs.decoder.complete execute owned large fsBase (noMemoryArgsData d) caller inputs.callPC stop rep 12 path



end Mochi.Machine.Mmap
