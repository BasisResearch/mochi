import MochiMread.NumberResult

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- The complete buffered-output result executes its actual return tail with the original caller frame. -/
theorem NumberOutputReady.finish
    {callerOwned generationOwned outputOwned : BitVec 64 → Prop}
    {caller entered before outputCaller : MachineData} {base stop : Int64}
    {initialPayload stderr : ByteArray} {text expected : List UInt8}
    (resources : NumberNativeResources callerOwned generationOwned outputOwned caller base stop initialPayload)
    (entry : NumberEntered caller entered)
    (generated : NumberGenerated generationOwned entered (numberScratch caller) text.reverse before)
    (started : NumberOutputStarted before outputCaller base initialPayload.size.toUInt64)
    (state : WorldState ProcessWorld)
    (ready : NumberOutputReady outputOwned outputCaller base stderr expected state) :
    Eventually numberMachine (NumberResult callerOwned caller base stop stderr expected) state := by
  rcases state with ⟨⟨current,pc⟩,⟨output,status⟩⟩
  rcases ready with normal | failed
  · obtain ⟨position,live,errorStream,payload,input,represented⟩ := normal
    dsimp only at position live errorStream input represented
    subst pc
    subst status
    have returned := put_number_return_world resources entry generated started input ⟨output,none⟩ rfl
    apply eventually_weaken numberMachine _ _ _ ?_ returned
    rintro final ⟨position,sameWorld,frame,vectors,count,buffer⟩
    apply Or.inl
    refine ⟨position,?_,?_,frame,vectors,payload,input.capacity,count,buffer,?_⟩
    · rw [sameWorld]
    · rw [sameWorld]
      exact errorStream
    · rw [sameWorld]
      exact represented
  · exact Eventually.done _ (Or.inr failed)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.NumberOutputReady.finish
