import MochiMread.NumberBufferTail

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Buffered output reaches the actual POP entry with its complete logical bytes, or exits after a prefix. -/
def NumberOutputReady (owned : BitVec 64 → Prop) (caller : MachineData) (base : Int64)
    (stderr : ByteArray) (expected : List UInt8) (final : WorldState ProcessWorld) : Prop :=
  (final.cpu.pc=base+195 ∧ final.world.status=none ∧ final.world.output.stderr=stderr ∧
    ∃ payload : ByteArray, NumberBufferInput owned caller base [] payload final.cpu.data ∧
      final.world.output.stdout.toList++payload.toList=expected) ∨
  (final.world.status=some 3 ∧ final.world.output.stderr=stderr ∧
    List.IsPrefix final.world.output.stdout.toList expected)

/-- Every represented suffix finishes through the actual pointer branch, insertion and partial-write loops. -/
theorem put_number_output_tail_loop_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (base : Int64) (resources : NumberOutputResources owned caller base)
    (expected : List UInt8) (stderr : ByteArray) :
    ∀ text (data : MachineData) (payload : ByteArray) (output : OutputWorld),
      NumberBufferInput owned caller base text payload data → output.stderr=stderr →
      output.stdout.toList++payload.toList++text=expected →
      Eventually numberMachine (NumberOutputReady owned caller base stderr expected)
        ⟨⟨data,base+190⟩,⟨output,none⟩⟩ := by
  intro text
  induction text with
  | nil =>
    intro data payload output input errorStream represented
    have tested := put_number_buffer_tail_world owned caller data base resources [] payload
      ⟨output,none⟩ rfl input
    apply eventually_trans numberMachine _ _ _ tested
    rintro ⟨⟨current,pc⟩,world⟩ ⟨position,sameWorld,currentInput⟩
    dsimp only at position sameWorld currentInput
    simp only [↓reduceIte] at position
    subst pc
    subst world
    apply Eventually.done
    exact Or.inl ⟨rfl,rfl,errorStream,payload,currentInput,by simpa only [List.append_nil] using represented⟩
  | cons byte rest induction =>
    intro data payload output input errorStream represented
    have tested := put_number_buffer_tail_world owned caller data base resources (byte::rest) payload
      ⟨output,none⟩ rfl input
    apply eventually_trans numberMachine _ _ _ tested
    rintro ⟨⟨current,pc⟩,world⟩ ⟨position,sameWorld,currentInput⟩
    dsimp only at position sameWorld currentInput
    simp only [reduceCtorEq,↓reduceIte] at position
    subst pc
    subst world
    have consumed := put_number_byte_world owned caller current base resources byte rest expected payload stderr output
      currentInput errorStream represented
    apply eventually_trans numberMachine _ _ _ consumed
    rintro ⟨⟨next,pc⟩,⟨nextOutput,status⟩⟩ result
    rcases result with normal | failed
    · obtain ⟨position,live,sameError,nextPayload,nextInput,nextRepresented⟩ := normal
      dsimp only at position live sameError nextInput nextRepresented
      subst pc
      subst status
      exact induction next nextPayload nextOutput nextInput sameError nextRepresented
    · exact Eventually.done _ (Or.inr failed)

/-- A nonempty original decimal byte sequence completes from its real first source load. -/
theorem put_number_output_loop_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base : Int64) (resources : NumberOutputResources owned caller base) (byte : UInt8)
    (rest expected : List UInt8) (payload stderr : ByteArray) (output : OutputWorld)
    (input : NumberBufferInput owned caller base (byte::rest) payload data)
    (errorStream : output.stderr=stderr)
    (represented : output.stdout.toList++payload.toList++(byte::rest)=expected) :
    Eventually numberMachine (NumberOutputReady owned caller base stderr expected)
      ⟨⟨data,base+155⟩,⟨output,none⟩⟩ := by
  have consumed := put_number_byte_world owned caller data base resources byte rest expected payload stderr output
    input errorStream represented
  apply eventually_trans numberMachine _ _ _ consumed
  rintro ⟨⟨next,pc⟩,⟨nextOutput,status⟩⟩ result
  rcases result with normal | failed
  · obtain ⟨position,live,sameError,nextPayload,nextInput,nextRepresented⟩ := normal
    dsimp only at position live sameError nextInput nextRepresented
    subst pc
    subst status
    exact put_number_output_tail_loop_world owned caller base resources expected stderr rest next
      nextPayload nextOutput nextInput sameError nextRepresented
  · exact Eventually.done _ (Or.inr failed)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_number_output_tail_loop_world
#print axioms Mochi.Machine.Mread.put_number_output_loop_world
