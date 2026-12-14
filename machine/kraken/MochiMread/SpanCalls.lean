import MochiMread.SpanChecks
import MochiMmap.NearCall
import MochiMmap.Fragments

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The emitted CALL pushes its actual linked return address. -/
theorem span_call_60_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+60≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+65),base-1504⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+60⟩ := by
  have callCode : BytesAt data.dmem (base+60).toBitVec [0xe8,0xdf,0xf9,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerSpanBytes [0xe8,0xdf,0xf9,0xff,0xff] 60 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (60 : Int64).toBitVec=60#64 by rfl] using fragment
  have fetched := span_fetch_60 _ base code
  have standard := rel32_call_fetchF (base+60) 0xdf 0xf9 0xff 0xff callCode
  refine near_call_continue execute data (base+60) (base-1504) stop 0xdf 0xf9 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+60) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-1504=base+(-1504)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (60+5 : Int64)=65 by rfl] using resume

/-- The emitted CALL pushes its actual linked return address. -/
theorem span_call_109_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+109≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+114),base-1504⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+109⟩ := by
  have callCode : BytesAt data.dmem (base+109).toBitVec [0xe8,0xae,0xf9,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerSpanBytes [0xe8,0xae,0xf9,0xff,0xff] 109 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (109 : Int64).toBitVec=109#64 by rfl] using fragment
  have fetched := span_fetch_109 _ base code
  have standard := rel32_call_fetchF (base+109) 0xae 0xf9 0xff 0xff callCode
  refine near_call_continue execute data (base+109) (base-1504) stop 0xae 0xf9 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+109) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-1504=base+(-1504)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (109+5 : Int64)=114 by rfl] using resume

/-- The emitted CALL pushes its actual linked return address. -/
theorem span_call_147_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+147≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+152),base-1504⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+147⟩ := by
  have callCode : BytesAt data.dmem (base+147).toBitVec [0xe8,0x88,0xf9,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerSpanBytes [0xe8,0x88,0xf9,0xff,0xff] 147 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (147 : Int64).toBitVec=147#64 by rfl] using fragment
  have fetched := span_fetch_147 _ base code
  have standard := rel32_call_fetchF (base+147) 0x88 0xf9 0xff 0xff callCode
  refine near_call_continue execute data (base+147) (base-1504) stop 0x88 0xf9 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+147) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-1504=base+(-1504)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (147+5 : Int64)=152 by rfl] using resume

/-- The emitted CALL pushes its actual linked return address. -/
theorem span_call_184_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (data : MachineData) (base stop : Int64)
    (old : Int) (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (outside : base+184≠stop)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : runsWith execute stop post fuel ⟨nearCallData data (base+189),base-704⟩) :
    runsWith execute stop post (fuel+1) ⟨data,base+184⟩ := by
  have callCode : BytesAt data.dmem (base+184).toBitVec [0xe8,0x83,0xfc,0xff,0xff] := by
    have fragment := bytesAt_fragment base.toBitVec readerSpanBytes [0xe8,0x83,0xfc,0xff,0xff] 184 code (by rfl) (by decide)
    simpa only [Int64.toBitVec_add,Int64.toBitVec_ofNat',show (184 : Int64).toBitVec=184#64 by rfl] using fragment
  have fetched := span_fetch_184 _ base code
  have standard := rel32_call_fetchF (base+184) 0x83 0xfc 0xff 0xff callCode
  refine near_call_continue execute data (base+184) (base-704) stop 0x83 0xfc 0xff 0xff
    old fuel post ?_ callCode ?_ outside slot ?_
  · rw [executor.scalar data (base+184) _ fetched]
    simp only [stepWith,standard,fetched]
    rfl
  · simp only [Int64.add_assoc]
    change base-704=base+(-704)
    rw [Int64.sub_eq_add_neg]
  · simpa only [Int64.add_assoc,show (184+5 : Int64)=189 by rfl] using resume

/-- The actual CALL, word load and RET preserve all other native registers. -/
theorem span_word_60_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (old value : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (helper : BytesAt data.dmem (base-1504).toBitVec readWordBytes)
    (helperOwned : ∀ index, index<readWordBytes.length → owned ((base-1504).toBitVec+BitVec.ofNat 64 index))
    (readOwned : ∀ index, index<8 → owned
      (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (outside : base+60≠stop)
    (helperOutside : base-1504≠stop ∧ (base-1504)+4≠stop)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData, current.dmem=(nearCallData data (base+65)).dmem →
      current.zmms=data.zmms →
      current.regs={data.regs with rax := UInt64.ofBitVec (BitVec.ofInt 64 value)} →
      runsWith execute stop post fuel ⟨current,base+65⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+60⟩ := by
  refine span_call_60_exec execute executor data base stop old (fuel+2) post code outside slot ?_
  let called := nearCallData data (base+65)
  have frame : ∀ address, owned address → called.dmem.get? address=data.dmem.get? address :=
    nearCallData_memory owned data (base+65) disjoint
  have helperAfter := bytesAt_frame frame helperOwned helper
  obtain ⟨returnValue,returnLoaded,encoded⟩ := nearCallData_returnPC data (base+65)
  refine rows_word_continue_encoded_exec execute executor called (base-1504) (base+65) stop value
    returnValue fuel post helperAfter helperOutside ?_ returnLoaded encoded ?_
  · change Mem.loadInt called.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value
    rw [loadInt_frame _ 8 frame readOwned]
    exact readable
  · intro loaded memory vectors registers
    apply resume loaded
    · exact memory
    · simpa only [called,nearCallData,eqCallData] using vectors
    · simp only [registers,called,nearCallData,eqCallData,UInt64.sub_add_cancel]

/-- The actual CALL, word load and RET preserve all other native registers. -/
theorem span_word_109_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (old value : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (helper : BytesAt data.dmem (base-1504).toBitVec readWordBytes)
    (helperOwned : ∀ index, index<readWordBytes.length → owned ((base-1504).toBitVec+BitVec.ofNat 64 index))
    (readOwned : ∀ index, index<8 → owned
      (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (outside : base+109≠stop)
    (helperOutside : base-1504≠stop ∧ (base-1504)+4≠stop)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData, current.dmem=(nearCallData data (base+114)).dmem →
      current.zmms=data.zmms →
      current.regs={data.regs with rax := UInt64.ofBitVec (BitVec.ofInt 64 value)} →
      runsWith execute stop post fuel ⟨current,base+114⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+109⟩ := by
  refine span_call_109_exec execute executor data base stop old (fuel+2) post code outside slot ?_
  let called := nearCallData data (base+114)
  have frame : ∀ address, owned address → called.dmem.get? address=data.dmem.get? address :=
    nearCallData_memory owned data (base+114) disjoint
  have helperAfter := bytesAt_frame frame helperOwned helper
  obtain ⟨returnValue,returnLoaded,encoded⟩ := nearCallData_returnPC data (base+114)
  refine rows_word_continue_encoded_exec execute executor called (base-1504) (base+114) stop value
    returnValue fuel post helperAfter helperOutside ?_ returnLoaded encoded ?_
  · change Mem.loadInt called.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value
    rw [loadInt_frame _ 8 frame readOwned]
    exact readable
  · intro loaded memory vectors registers
    apply resume loaded
    · exact memory
    · simpa only [called,nearCallData,eqCallData] using vectors
    · simp only [registers,called,nearCallData,eqCallData,UInt64.sub_add_cancel]

/-- The actual CALL, word load and RET preserve all other native registers. -/
theorem span_word_147_exec (execute : MachineState → Effects)
    (executor : ReaderScalarExecutor execute) (owned : BitVec 64 → Prop)
    (data : MachineData) (base stop : Int64) (old value : Int)
    (fuel : Nat) (post : MachineState → Prop)
    (code : BytesAt data.dmem base.toBitVec readerSpanBytes)
    (helper : BytesAt data.dmem (base-1504).toBitVec readWordBytes)
    (helperOwned : ∀ index, index<readWordBytes.length → owned ((base-1504).toBitVec+BitVec.ofNat 64 index))
    (readOwned : ∀ index, index<8 → owned
      (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec+BitVec.ofNat 64 index))
    (disjoint : ∀ address, owned address → ∀ index, index<8 →
      address≠data.regs.rsp.toBitVec-8#64+BitVec.ofNat 64 index)
    (outside : base+147≠stop)
    (helperOutside : base-1504≠stop ∧ (base-1504)+4≠stop)
    (readable : Mem.loadInt data.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value)
    (slot : Mem.loadInt data.dmem (data.regs.rsp.toBitVec-8#64) 8=some old)
    (resume : ∀ current : MachineData, current.dmem=(nearCallData data (base+152)).dmem →
      current.zmms=data.zmms →
      current.regs={data.regs with rax := UInt64.ofBitVec (BitVec.ofInt 64 value)} →
      runsWith execute stop post fuel ⟨current,base+152⟩) :
    runsWith execute stop post (fuel+3) ⟨data,base+147⟩ := by
  refine span_call_147_exec execute executor data base stop old (fuel+2) post code outside slot ?_
  let called := nearCallData data (base+152)
  have frame : ∀ address, owned address → called.dmem.get? address=data.dmem.get? address :=
    nearCallData_memory owned data (base+152) disjoint
  have helperAfter := bytesAt_frame frame helperOwned helper
  obtain ⟨returnValue,returnLoaded,encoded⟩ := nearCallData_returnPC data (base+152)
  refine rows_word_continue_encoded_exec execute executor called (base-1504) (base+152) stop value
    returnValue fuel post helperAfter helperOutside ?_ returnLoaded encoded ?_
  · change Mem.loadInt called.dmem (data.regs.rdi.toBitVec+data.regs.rsi.toBitVec) 8=some value
    rw [loadInt_frame _ 8 frame readOwned]
    exact readable
  · intro loaded memory vectors registers
    apply resume loaded
    · exact memory
    · simpa only [called,nearCallData,eqCallData] using vectors
    · simp only [registers,called,nearCallData,eqCallData,UInt64.sub_add_cancel]

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.span_call_60_exec
#print axioms Mochi.Machine.Mread.span_call_109_exec
#print axioms Mochi.Machine.Mread.span_call_147_exec
#print axioms Mochi.Machine.Mread.span_call_184_exec
#print axioms Mochi.Machine.Mread.span_word_60_exec
#print axioms Mochi.Machine.Mread.span_word_109_exec
#print axioms Mochi.Machine.Mread.span_word_147_exec
