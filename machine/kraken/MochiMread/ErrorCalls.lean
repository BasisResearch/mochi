import MochiMread.ErrorScalarFetch
import MochiMmap.NearCall
import MochiMmap.Fragments

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual emitted CALL pushes its linked return address before entering the helper. -/
theorem die3_call_15_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : base+15≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+20),base+Int64.ofInt (-832)⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+15⟩ := by
  have callCode : BytesAt data.dmem (base+15).toBitVec [0xe8,0xac,0xfc,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerDie3Bytes [0xe8,0xac,0xfc,0xff,0xff] 15 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (15 : Int64).toBitVec=15#64 by rfl] using fragment
  have fetched := die3_scalar_fetch_15 _ base code
  have standard := rel32_call_fetchF (base+15) 0xac 0xfc 0xff 0xff callCode
  refine near_call_continue execute data (base+15) (base+Int64.ofInt (-832)) stop 0xac 0xfc 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+15) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    rfl
  · simpa only [Int64.add_assoc,show (15+5 : Int64)=20 by rfl] using resume

/-- The actual emitted CALL pushes its linked return address before entering the helper. -/
theorem die3_call_23_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : base+23≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+28),base+Int64.ofInt (-560)⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+23⟩ := by
  have callCode : BytesAt data.dmem (base+23).toBitVec [0xe8,0xb4,0xfd,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerDie3Bytes [0xe8,0xb4,0xfd,0xff,0xff] 23 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (23 : Int64).toBitVec=23#64 by rfl] using fragment
  have fetched := die3_scalar_fetch_23 _ base code
  have standard := rel32_call_fetchF (base+23) 0xb4 0xfd 0xff 0xff callCode
  refine near_call_continue execute data (base+23) (base+Int64.ofInt (-560)) stop 0xb4 0xfd 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+23) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    rfl
  · simpa only [Int64.add_assoc,show (23+5 : Int64)=28 by rfl] using resume

/-- The actual emitted CALL pushes its linked return address before entering the helper. -/
theorem die3_call_36_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : base+36≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+41),base+Int64.ofInt (-560)⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+36⟩ := by
  have callCode : BytesAt data.dmem (base+36).toBitVec [0xe8,0xa7,0xfd,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerDie3Bytes [0xe8,0xa7,0xfd,0xff,0xff] 36 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (36 : Int64).toBitVec=36#64 by rfl] using fragment
  have fetched := die3_scalar_fetch_36 _ base code
  have standard := rel32_call_fetchF (base+36) 0xa7 0xfd 0xff 0xff callCode
  refine near_call_continue execute data (base+36) (base+Int64.ofInt (-560)) stop 0xa7 0xfd 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+36) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    rfl
  · simpa only [Int64.add_assoc,show (36+5 : Int64)=41 by rfl] using resume

/-- The actual emitted CALL pushes its linked return address before entering the helper. -/
theorem die3_call_49_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : base+49≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+54),base+Int64.ofInt (-560)⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+49⟩ := by
  have callCode : BytesAt data.dmem (base+49).toBitVec [0xe8,0x9a,0xfd,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerDie3Bytes [0xe8,0x9a,0xfd,0xff,0xff] 49 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (49 : Int64).toBitVec=49#64 by rfl] using fragment
  have fetched := die3_scalar_fetch_49 _ base code
  have standard := rel32_call_fetchF (base+49) 0x9a 0xfd 0xff 0xff callCode
  refine near_call_continue execute data (base+49) (base+Int64.ofInt (-560)) stop 0x9a 0xfd 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+49) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    rfl
  · simpa only [Int64.add_assoc,show (49+5 : Int64)=54 by rfl] using resume

/-- The actual emitted CALL pushes its linked return address before entering the helper. -/
theorem die3_call_59_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDie3Bytes)
    (outside : base+59≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+64),base+Int64.ofInt (-128)⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+59⟩ := by
  have callCode : BytesAt data.dmem (base+59).toBitVec [0xe8,0x40,0xff,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerDie3Bytes [0xe8,0x40,0xff,0xff,0xff] 59 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (59 : Int64).toBitVec=59#64 by rfl] using fragment
  have fetched := die3_scalar_fetch_59 _ base code
  have standard := rel32_call_fetchF (base+59) 0x40 0xff 0xff 0xff callCode
  refine near_call_continue execute data (base+59) (base+Int64.ofInt (-128)) stop 0x40 0xff 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+59) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    rfl
  · simpa only [Int64.add_assoc,show (59+5 : Int64)=64 by rfl] using resume

/-- The actual emitted CALL pushes its linked return address before entering the helper. -/
theorem die_call_4_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDieBytes)
    (outside : base+4≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+9),base+Int64.ofInt (-160)⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+4⟩ := by
  have callCode : BytesAt data.dmem (base+4).toBitVec [0xe8,0x57,0xff,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerDieBytes [0xe8,0x57,0xff,0xff,0xff] 4 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (4 : Int64).toBitVec=4#64 by rfl] using fragment
  have fetched := die_scalar_fetch_4 _ base code
  have standard := rel32_call_fetchF (base+4) 0x57 0xff 0xff 0xff callCode
  refine near_call_continue execute data (base+4) (base+Int64.ofInt (-160)) stop 0x57 0xff 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+4) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    rfl
  · simpa only [Int64.add_assoc,show (4+5 : Int64)=9 by rfl] using resume

/-- The actual emitted CALL pushes its linked return address before entering the helper. -/
theorem damaged_call_14_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerDamagedBytes)
    (outside : base+14≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+19),base+Int64.ofInt (-16)⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+14⟩ := by
  have callCode : BytesAt data.dmem (base+14).toBitVec [0xe8,0xdd,0xff,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerDamagedBytes [0xe8,0xdd,0xff,0xff,0xff] 14 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (14 : Int64).toBitVec=14#64 by rfl] using fragment
  have fetched := damaged_scalar_fetch_14 _ base code
  have standard := rel32_call_fetchF (base+14) 0xdd 0xff 0xff 0xff callCode
  refine near_call_continue execute data (base+14) (base+Int64.ofInt (-16)) stop 0xdd 0xff 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+14) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    rfl
  · simpa only [Int64.add_assoc,show (14+5 : Int64)=19 by rfl] using resume

end Mochi.Machine.Mread
