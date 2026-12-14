import MochiMread.NumberReturnFrame

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith

/-- The actual POP/RET completes with its original return PC, caller frame and represented pending output. -/
theorem put_number_return_world
    {callerOwned generationOwned outputOwned : BitVec 64 → Prop}
    {caller entered before outputCaller current : MachineData} {base stop : Int64}
    {initialPayload payload : ByteArray} {text : List UInt8}
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop initialPayload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before outputCaller base initialPayload.size.toUInt64)
    (input : NumberBufferInput outputOwned outputCaller base [] payload current)
    (world : ProcessWorld) (live : world.status=none) :
    Eventually numberMachine
      (fun final => final.cpu.pc=stop ∧ final.world=world ∧
        (∃ value, ByteReturn callerOwned caller value final.cpu) ∧ final.cpu.data.zmms=caller.zmms ∧
        Mem.loadInt final.cpu.data.dmem (base+2121456).toBitVec 8=some (payload.size : Int) ∧
        BytesAt final.cpu.data.dmem (base+2121488).toBitVec payload.toList)
      ⟨⟨current,base+195⟩,world⟩ := by
  obtain ⟨saved,savedSlot,savedBits⟩ := input.savedWord resources entry generated started
  let post := fun state : MachineState =>
    (∃ value, ByteReturn callerOwned caller value state) ∧ state.data.zmms=caller.zmms ∧
    Mem.loadInt state.data.dmem (base+2121456).toBitVec 8=some (payload.size : Int) ∧
    BytesAt state.data.dmem (base+2121488).toBitVec payload.toList
  have outputResources := started.outputResources resources entry generated
  have cpu : runsWith (optionalCpuEngine numberCpu) stop post 2 ⟨current,base+195⟩ := by
    apply put_number_return_tail_exec current base stop saved 0 post
      (outputResources.currentCode input.toNumberBufferCore) resources.returnOutside savedSlot
      (input.returnWord resources entry generated started)
    intro after memory vectors registers
    have returned := put_number_return_frame resources entry generated started input saved savedBits memory vectors registers
    exact ⟨returned.1,returned.2,by rw [memory]; exact input.countWord,by rw [memory]; exact input.bufferBytes⟩
  have completed := number_cpu_block_world stop post 2 ⟨current,base+195⟩ world live cpu
  apply eventually_weaken numberMachine _ _ _ ?_ completed
  rintro final ⟨position,⟨frame,vectors,count,buffer⟩,sameWorld⟩
  exact ⟨position,sameWorld,frame,vectors,count,buffer⟩

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_return_world
