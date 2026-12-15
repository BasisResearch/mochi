import MochiMread.AdviceEntryWorld
import MochiMread.AdviceTickWorld

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Physical continuation after the original entry and every required cache-advice iteration. -/
structure PutSliceDispatchComplete (data : MachineData) (base : Int64) (counter : UInt64)
    (world : OutputWorld) (final : WorldState ProcessWorld) : Prop where
  continuation : final.cpu.pc=base+235
  memory : final.cpu.data.dmem=Mem.storeInt (putSlicePrologueData data).dmem
    (base+2119552).toBitVec 8
    (if (data.regs.rcx+counter).toNat≤262143 then (data.regs.rcx+counter).toBitVec.toInt else 0)
  frame : PutSlicePopFrame data final.cpu.data
  source : final.cpu.data.regs.r8=data.regs.rdi+data.regs.rdx
  length : final.cpu.data.regs.r9=data.regs.rcx
  counter : Mem.loadInt final.cpu.data.dmem (base+2119552).toBitVec 8=
    some (if (data.regs.rcx+counter).toNat≤262143 then ((data.regs.rcx+counter).toNat : Int) else 0)
  output : final.world=⟨world,none⟩

/-- The original function reaches its actual positive-body dispatch through either tick branch. -/
theorem put_slice_dispatch_complete_world (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (counter : UInt64) (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (counterOwned : ∀ index, index<8 → owned ((base+2119552).toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (small : data.regs.rcx.toNat≤262143)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    Eventually adviceMachine (PutSliceDispatchComplete data base counter world)
      ⟨⟨data,base⟩,⟨world,none⟩⟩ := by
  have entered := put_slice_dispatch_entry_world owned data base counter world code
    codeOwned counterOwned separate slots counterWord lengthBound offsetBound small
  apply eventually_trans adviceMachine _ _ _ entered
  rintro ⟨⟨current,pc⟩,output⟩ ⟨position,entry,sameWorld⟩
  change output=⟨world,none⟩ at sameWorld
  subst output
  have counterCurrent : Mem.loadInt current.dmem (base+2119552).toBitVec 8=
      some ((data.regs.rcx+counter).toNat : Int) := by
    rw [entry.memory]
    exact load_stored_u64 (putSlicePrologueData data).dmem
      (base+2119552).toBitVec (data.regs.rcx+counter).toBitVec
  have pop : PutSlicePopFrame data current := by
    constructor
    · exact entry.vectors
    · change current.regs.rsp=(putSlicePrologueData data).regs.rsp
      rw [entry.registers]
    · change current.regs.r14=data.regs.r14
      rw [entry.registers,put_slice_prologue_registers]
    · change current.regs.r15=data.regs.r15
      rw [entry.registers,put_slice_prologue_registers]
  by_cases bounded : (data.regs.rcx+counter).toNat≤262143
  · have location : pc=base+235 := by simpa only [bounded,↓reduceIte] using position
    subst pc
    apply Eventually.done
    refine ⟨rfl,?_,pop,?_,?_,?_,rfl⟩
    · simpa only [bounded,↓reduceIte] using entry.memory
    · rw [entry.registers]
    · rw [entry.registers]
    · simpa only [bounded,↓reduceIte] using counterCurrent
  · have location : pc=base+153 := by simpa only [bounded,↓reduceIte] using position
    subst pc
    have currentCode : BytesAt current.dmem base.toBitVec readerPutSliceBytes := by
      rw [entry.memory]
      intro index inside
      have original := (put_slice_prologue_frame owned data separate _ (codeOwned index inside)).trans
        (code index inside)
      exact (Mem.get?_storeInt_of_ne (putSlicePrologueData data).dmem
        (base+2119552).toBitVec (base.toBitVec+BitVec.ofNat 64 index) 8
        (data.regs.rcx+counter).toBitVec.toInt
        (fun slot within => put_slice_counter_code_disjoint base index slot
          (by simpa only [show readerPutSliceBytes.length=837 by rfl] using inside) within)).trans original
    have currentMaps : PutSliceAdviceMaps current.dmem base count := by rw [entry.memory]; exact maps
    have advised := put_slice_advice_complete_world current base world count
      ((data.regs.rcx+counter).toNat : Int) currentCode currentMaps counterCurrent admission
    apply eventually_weaken adviceMachine _ _ _ ?_ advised
    intro final completed
    have memory : final.cpu.data.dmem=Mem.storeInt (putSlicePrologueData data).dmem
        (base+2119552).toBitVec 8 0 := by
      rw [completed.frame.frame.memory,entry.memory]
      exact Mem.storeBytes_storeBytes (putSlicePrologueData data).dmem (base+2119552).toBitVec
        (Int.toBytes 8 (data.regs.rcx+counter).toBitVec.toInt) (Int.toBytes 8 0)
        (by simp only [Int.toBytes_length])
    refine ⟨completed.continuation,?_,⟨completed.frame.frame.vectors.trans pop.vectors,
        completed.frame.frame.stack.trans pop.stack,
        completed.frame.frame.r14.trans pop.r14,completed.frame.frame.r15.trans pop.r15⟩,
      ?_,?_,?_,completed.output⟩
    · simpa only [bounded,↓reduceIte] using memory
    · calc
        final.cpu.data.regs.r8=current.regs.r8 := completed.frame.frame.r8
        _=data.regs.rdi+data.regs.rdx := by rw [entry.registers]
    · calc
        final.cpu.data.regs.r9=current.regs.r9 := completed.frame.frame.r9
        _=data.regs.rcx := by rw [entry.registers]
    · simpa only [bounded,↓reduceIte] using completed.counter

/-- Every finite prefix from the original entry through cache maintenance is safe. -/
theorem put_slice_dispatch_complete_safe (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (counter : UInt64) (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (counterOwned : ∀ index, index<8 → owned ((base+2119552).toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (small : data.regs.rcx.toNat≤262143)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∀ steps, safePrefix adviceMachine (PutSliceDispatchComplete data base counter world)
      steps ⟨⟨data,base⟩,⟨world,none⟩⟩ :=
  eventually_safe_prefixes (put_slice_dispatch_complete_world owned data base counter world count code codeOwned counterOwned separate slots counterWord lengthBound offsetBound small maps admission)

/-- The original entry and both tick branches have an inhabited physical continuation. -/
theorem put_slice_dispatch_complete_witness (owned : BitVec 64 → Prop) (data : MachineData)
    (base : Int64) (counter : UInt64) (world : OutputWorld) (count : Nat)
    (code : BytesAt data.dmem base.toBitVec readerPutSliceBytes)
    (codeOwned : ∀ index, index<readerPutSliceBytes.length → owned (base.toBitVec+BitVec.ofNat 64 index))
    (counterOwned : ∀ index, index<8 → owned ((base+2119552).toBitVec+BitVec.ofNat 64 index))
    (separate : ∀ address, owned address → ∀ offset : Nat, offset∈[8,16,24,32] →
      ∀ index, index<8 → address≠data.regs.rsp.toBitVec-BitVec.ofNat 64 offset+BitVec.ofNat 64 index)
    (slots : PutSliceStackWords data 4)
    (counterWord : Mem.loadInt data.dmem (base+2119552).toBitVec 8=some (counter.toNat : Int))
    (lengthBound : data.regs.rcx.toNat≤data.regs.rsi.toNat)
    (offsetBound : data.regs.rdx.toNat≤data.regs.rsi.toNat-data.regs.rcx.toNat)
    (small : data.regs.rcx.toNat≤262143)
    (maps : PutSliceAdviceMaps
      (Mem.storeInt (putSlicePrologueData data).dmem (base+2119552).toBitVec 8
        (data.regs.rcx+counter).toBitVec.toInt) base count)
    (admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
      input.state=⟨ready,base+209⟩ ∧ input.pending=output ∧ Admitted input) :
    ∃ final, PutSliceDispatchComplete data base counter world final :=
  advice_eventually_witness _ _ (put_slice_dispatch_complete_world owned data base counter world count code codeOwned counterOwned separate slots counterWord lengthBound offsetBound small maps admission)

/-- Every completed original entry leaves a bounded physical touched counter. -/
theorem put_slice_dispatch_counter_bounded (data : MachineData) (base : Int64)
    (counter : UInt64) (world : OutputWorld) (final : WorldState ProcessWorld)
    (completed : PutSliceDispatchComplete data base counter world final) :
    ∃ next : UInt64, next.toNat≤262143 ∧
      Mem.loadInt final.cpu.data.dmem (base+2119552).toBitVec 8=some (next.toNat : Int) := by
  by_cases bounded : (data.regs.rcx+counter).toNat≤262143
  · refine ⟨data.regs.rcx+counter,bounded,?_⟩
    simpa only [bounded,↓reduceIte] using completed.counter
  · refine ⟨0,(by decide),?_⟩
    change Mem.loadInt final.cpu.data.dmem (base+2119552).toBitVec 8=some (0 : Int)
    exact completed.counter.trans (by rw [if_neg bounded])

end Mochi.Machine.Mread
