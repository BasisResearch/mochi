import MochiMread.TextTouchedMemory

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure TextLatinPrefixInputs (data : MachineData) (base : Int64)
    (size offset pointer counter : UInt64) (count : Nat) : Prop where
  code : BytesAt data.dmem base.toBitVec readerPutTextBytes
  sizeWord : Mem.loadInt data.dmem (base+2113880).toBitVec 8=some (size.toNat : Int)
  offsetWord : Mem.loadInt data.dmem data.regs.rsp.toBitVec 8=some (offset.toNat : Int)
  pointerWord : Mem.loadInt data.dmem (base+2113872).toBitVec 8=some (pointer.toNat : Int)
  counterWord : Mem.loadInt data.dmem (base+2117984).toBitVec 8=some (counter.toNat : Int)
  lengthBound : data.regs.r9.toNat≤size.toNat
  offsetBound : offset.toNat≤size.toNat-data.regs.r9.toNat
  maps : TextAdviceMaps
    (Mem.storeInt data.dmem (base+2117984).toBitVec 8 (data.regs.r9+counter).toBitVec.toInt) base count
  admission : ∀ (ready : MachineData) (output : OutputWorld), ∃ input : Input OutputWorld,
    input.state=⟨ready,base+160⟩ ∧ input.pending=output ∧ Admitted input

/-- Physical state at the original Latin loop or its empty-input bypass after every pre-loop instruction. -/
structure TextLatinPrefixResult (data : MachineData) (base : Int64)
    (offset pointer counter : UInt64) (world : OutputWorld) (final : WorldState ProcessWorld) : Prop where
  continuation : final.cpu.pc=base+(if (pointer+offset).toNat<
    (data.regs.r9+(pointer+offset)).toNat then 216 else 267)
  frame : TextAdviceFrame
    {data with
      dmem := Mem.storeInt data.dmem (base+2117984).toBitVec 8
        (if (data.regs.r9+counter).toNat≤262143 then (data.regs.r9+counter).toBitVec.toInt else 0)
      regs := {data.regs with rbp := offset,r9 := data.regs.r9+(pointer+offset)}} final.cpu.data
  source : final.cpu.data.regs.r8=pointer+offset
  buffer : final.cpu.data.regs.r10=UInt64.ofBitVec (base+2118240).toBitVec
  descriptor : final.cpu.data.regs.rdi=1
  counter : ∃ next : UInt64, next.toNat≤262143 ∧
    Mem.loadInt final.cpu.data.dmem (base+2117984).toBitVec 8=some (next.toNat : Int)
  output : final.world=⟨world,none⟩

/-- The actual admitted Latin prefix includes both source checks, complete cache maintenance and source setup. -/
theorem text_latin_prefix_world (data : MachineData) (base : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (world : OutputWorld)
    (inputs : TextLatinPrefixInputs data base size offset pointer counter count) :
    Eventually textMachine (TextLatinPrefixResult data base offset pointer counter world)
      ⟨⟨data,base+62⟩,⟨world,none⟩⟩ := by
  have bounded := text_latin_good_bounds_world data base size offset ⟨world,none⟩ rfl
    inputs.code inputs.sizeWord inputs.offsetWord inputs.lengthBound inputs.offsetBound
  apply eventually_trans textMachine _ _ _ bounded
  rintro ⟨⟨checked,pc⟩,output⟩ ⟨position,⟨checkedMemory,checkedVectors,checkedRegisters⟩,sameWorld⟩
  change pc=base+94 at position
  subst pc
  change output=⟨world,none⟩ at sameWorld
  subst output
  change checked.dmem=data.dmem at checkedMemory
  change checked.zmms=data.zmms at checkedVectors
  change checked.regs={data.regs with rax := size-data.regs.r9,rbp := offset} at checkedRegisters
  have ticked := text_latin_tick_complete_world checked base counter world count
    (by simpa only [checkedMemory] using inputs.code)
    (by simpa only [checkedMemory] using inputs.counterWord)
    (by simpa only [checkedMemory,checkedRegisters] using inputs.maps) inputs.admission
  apply eventually_trans textMachine _ _ _ ticked
  rintro ⟨⟨current,pc⟩,output⟩ result
  have position := result.continuation
  change pc=base+186 at position
  subst pc
  have sameWorld := result.output
  change output=⟨world,none⟩ at sameWorld
  subst output
  have currentCode := text_latin_tick_code_preserved checked base counter world _ result
    (by simpa only [checkedMemory] using inputs.code)
  have pointerWord : Mem.loadInt current.dmem (base+2113872).toBitVec 8=some (pointer.toNat : Int) := by
    rw [text_latin_tick_pointer_preserved checked base counter world _ result,checkedMemory]
    exact inputs.pointerWord
  have currentOffset : current.regs.rbp=offset := by
    simpa only [checkedRegisters] using result.frame.rbp
  have currentLength : current.regs.r9=data.regs.r9 := by
    simpa only [checkedRegisters] using result.frame.r9
  have prepared := text_latin_setup_world current base pointer ⟨world,none⟩ rfl currentCode pointerWord
  apply eventually_weaken textMachine _ _ _ ?_ prepared
  intro final setup
  obtain ⟨atBody,⟨memory,vectors,registers⟩,sameWorld⟩ := setup
  change final.cpu.data.dmem=current.dmem at memory
  change final.cpu.data.zmms=current.zmms at vectors
  change final.cpu.data.regs={current.regs with
    r8 := pointer+current.regs.rbp
    r9 := current.regs.r9+(pointer+current.regs.rbp)
    r10 := UInt64.ofBitVec (base+2118240).toBitVec
    rdi := 1} at registers
  refine ⟨?_,?_,?_,?_,?_,?_,sameWorld⟩
  · simpa only [currentOffset,currentLength] using atBody
  · refine ⟨?_,vectors.trans (result.frame.vectors.trans checkedVectors),?_,?_,?_,?_,?_,?_,?_⟩
    · have tickMemory := result.frame.memory
      change current.dmem=Mem.storeInt checked.dmem (base+2117984).toBitVec 8
        (if (checked.regs.r9+counter).toNat≤262143 then (checked.regs.r9+counter).toBitVec.toInt else 0) at tickMemory
      simpa only [checkedMemory,checkedRegisters] using memory.trans tickMemory
    · simpa only [registers,checkedRegisters] using result.frame.stack
    · simpa only [registers] using currentOffset
    · simp only [registers,currentOffset,currentLength]
    · simpa only [registers,checkedRegisters] using result.frame.r12
    · simpa only [registers,checkedRegisters] using result.frame.r13
    · simpa only [registers,checkedRegisters] using result.frame.r14
    · simpa only [registers,checkedRegisters] using result.frame.r15
  · simp only [registers,currentOffset]
  · rw [registers]
  · rw [registers]
  · obtain ⟨next,bound,word⟩ := text_latin_tick_counter_bounded checked base counter world _ result
    exact ⟨next,bound,by rw [memory]; exact word⟩

theorem text_latin_prefix_safe (data : MachineData) (base : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (world : OutputWorld)
    (inputs : TextLatinPrefixInputs data base size offset pointer counter count) :
    ∀ steps, safePrefix textMachine (TextLatinPrefixResult data base offset pointer counter world)
      steps ⟨⟨data,base+62⟩,⟨world,none⟩⟩ :=
  eventually_safe_prefixes (text_latin_prefix_world data base size offset pointer counter count world inputs)

theorem text_latin_prefix_witness (data : MachineData) (base : Int64)
    (size offset pointer counter : UInt64) (count : Nat) (world : OutputWorld)
    (inputs : TextLatinPrefixInputs data base size offset pointer counter count) :
    ∃ final, TextLatinPrefixResult data base offset pointer counter world final :=
  text_eventually_witness _ _ (text_latin_prefix_world data base size offset pointer counter count world inputs)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_latin_prefix_world
#print axioms Mochi.Machine.Mread.text_latin_prefix_safe
#print axioms Mochi.Machine.Mread.text_latin_prefix_witness
