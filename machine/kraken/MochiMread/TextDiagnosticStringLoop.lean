import MochiMread.TextDiagnosticStringBlocks

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
attribute [local irreducible] runsWith

theorem text_error_string_tail_loop_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop) :
    ∀ text (data : MachineData) (payload : ByteArray) (world : ProcessWorld),
      StringLoopInput owned caller base text payload data →
      (∀ byte, byte ∈ text → byte≠0) → payload.size+text.length≤65536 → world.status=none →
      Eventually textMachine (ErrorStringReady owned caller base payload text world)
        ⟨⟨data,base+74⟩,world⟩ := by
  intro text
  induction text with
  | nil =>
    intro data payload world input nonzero bound live
    have reached := text_put_string_tail_input_world owned caller data base stop resources [] payload world live input
    apply eventually_weaken textMachine _ _ _ ?_ reached
    rintro final ⟨position,currentInput,sameWorld⟩
    exact ⟨by simpa only [List.headD_nil,↓reduceIte] using position,sameWorld,payload,currentInput,by simp⟩
  | cons byte rest induction =>
    intro data payload world input nonzero bound live
    have byteNonzero : byte≠0 := nonzero byte (by simp)
    have shortBuffer : payload.size<65536 := by simp only [List.length_cons] at bound; omega
    have tested := text_put_string_tail_input_world owned caller data base stop resources (byte::rest) payload world live input
    apply eventually_trans textMachine _ _ _ tested
    rintro ⟨⟨current,pc⟩,currentWorld⟩ ⟨position,currentInput,sameWorld⟩
    change pc=base+(if (byte::rest).headD 0=0 then 128 else 79) at position
    simp only [List.headD_cons,byteNonzero,↓reduceIte] at position
    subst pc
    change currentWorld=world at sameWorld
    subst currentWorld
    have inserted := text_error_string_byte_world owned caller current base stop resources byte rest payload world live
      currentInput shortBuffer
    apply eventually_trans textMachine _ _ _ inserted
    rintro ⟨⟨next,pc⟩,nextWorld⟩ ⟨position,nextInput,sameWorld⟩
    change pc=base+74 at position
    subst pc
    change nextWorld=world at sameWorld
    subst nextWorld
    have completed := induction next (payload.push byte) world nextInput
      (fun value member => nonzero value (by simp only [List.mem_cons]; exact Or.inr member))
      (by simp only [ByteArray.size_push,List.length_cons] at *; omega) live
    apply eventually_weaken textMachine _ _ _ ?_ completed
    rintro final ⟨position,sameWorld,pending,lastInput,represented⟩
    refine ⟨position,sameWorld,pending,lastInput,?_⟩
    simpa only [Mochi.Impl.BA.toList_push,List.append_assoc,List.singleton_append] using represented

theorem text_error_string_guard_loop_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (byte : UInt8) (rest : List UInt8) (payload : ByteArray) (world : ProcessWorld)
    (input : StringLoopInput owned caller base (byte::rest) payload data)
    (nonzero : ∀ value, value ∈ (byte::rest) → value≠0)
    (bound : payload.size+(byte::rest).length≤65536) (live : world.status=none) :
    Eventually textMachine (ErrorStringReady owned caller base payload (byte::rest) world)
      ⟨⟨data,base+79⟩,world⟩ := by
  have inserted := text_error_string_byte_world owned caller data base stop resources byte rest payload world live input
    (by simp only [List.length_cons] at bound; omega)
  apply eventually_trans textMachine _ _ _ inserted
  rintro ⟨⟨next,pc⟩,nextWorld⟩ ⟨position,nextInput,sameWorld⟩
  change pc=base+74 at position
  subst pc
  change nextWorld=world at sameWorld
  subst nextWorld
  have completed := text_error_string_tail_loop_world owned caller base stop resources rest next (payload.push byte) world
    nextInput (fun value member => nonzero value (by simp only [List.mem_cons]; exact Or.inr member))
    (by simp only [ByteArray.size_push,List.length_cons] at *; omega) live
  apply eventually_weaken textMachine _ _ _ ?_ completed
  rintro final ⟨position,sameWorld,pending,lastInput,represented⟩
  refine ⟨position,sameWorld,pending,lastInput,?_⟩
  simpa only [Mochi.Impl.BA.toList_push,List.append_assoc,List.singleton_append] using represented

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.text_error_string_tail_loop_world
#print axioms Mochi.Machine.Mread.text_error_string_guard_loop_world
