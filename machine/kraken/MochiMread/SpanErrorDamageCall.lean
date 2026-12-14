import MochiMread.SpanErrorShortCpu

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

theorem span_error_damage_call_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+184≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+189),base+Int64.ofInt (-704)⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+184⟩ := by
  have callCode : BytesAt data.dmem (base+184).toBitVec [0xe8,0x83,0xfc,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerSpanBytes [0xe8,0x83,0xfc,0xff,0xff] 184 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (184 : Int64).toBitVec=184#64 by rfl] using fragment
  have fetched := span_fetch_184 _ base code
  have standard := rel32_call_fetchF (base+184) 0x83 0xfc 0xff 0xff callCode
  refine near_call_continue execute data (base+184) (base+Int64.ofInt (-704)) stop 0x83 0xfc 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+184) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    rfl
  · simpa only [Int64.add_assoc,show (184+5 : Int64)=189 by rfl] using resume

/-- Every forward span instruction differs from the backward diagnostic entry. -/
theorem span_error_damage_outside (base : Int64) (offset : Nat) (bounded : offset<189) :
    base+Int64.ofNat offset≠base+Int64.ofInt (-704) := by
  intro same
  have bits := congrArg Int64.toBitVec same
  change base.toBitVec+BitVec.ofNat 64 offset=base.toBitVec+(-704#64) at bits
  have equal := (BitVec.add_right_inj base.toBitVec).mp bits
  have values := congrArg BitVec.toNat equal
  change offset%2^64=18446744073709550912 at values
  rw [Nat.mod_eq_of_lt (by omega)] at values
  omega

end Mochi.Machine.Mread
