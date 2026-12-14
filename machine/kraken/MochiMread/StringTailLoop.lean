import MochiMread.StringByte

namespace Mochi.Machine.Mread
open Mochi.Machine.Mmap Syscall
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
attribute [local irreducible] runsWith optionalCpuEngine stringCpu stringMachine

/-- Every finite NUL-terminated source suffix completes through its real byte and write loops. -/
theorem put_string_tail_loop_world (owned : BitVec 64 → Prop) (caller : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (expected : List UInt8) (stderr : ByteArray) :
    ∀ text (data : MachineData) (payload : ByteArray) (output : OutputWorld),
      StringLoopInput owned caller base text payload data →
      (∀ byte, byte ∈ text → byte ≠ 0) → output.stderr=stderr →
      output.stdout.toList++payload.toList++text=expected →
      Eventually stringMachine (StringResult owned caller base stop stderr expected)
        ⟨⟨data,base+74⟩,⟨output,none⟩⟩ := by
  intro text
  induction text with
  | nil =>
    intro data payload output input nonzero errorStream represented
    have tested := put_string_tail_input_world owned caller data base stop resources [] payload
      ⟨output,none⟩ rfl input
    apply eventually_trans stringMachine _ _ _ tested
    rintro ⟨⟨current,pc⟩,world⟩ ⟨position,currentInput,sameWorld⟩
    change pc=base+128 at position
    subst pc
    change world=⟨output,none⟩ at sameWorld
    subst world
    exact put_string_pending_return_world owned caller current base stop resources output payload stderr expected
      currentInput.pending errorStream (by simpa only [List.append_nil] using represented)
  | cons byte rest induction =>
    intro data payload output input nonzero errorStream represented
    have byteNonzero : byte ≠ 0 := nonzero byte (by simp)
    have tested := put_string_tail_input_world owned caller data base stop resources (byte::rest) payload
      ⟨output,none⟩ rfl input
    apply eventually_trans stringMachine _ _ _ tested
    rintro ⟨⟨current,pc⟩,world⟩ ⟨position,currentInput,sameWorld⟩
    change pc=base+(if (byte::rest).headD 0=0 then 128 else 79) at position
    simp only [List.headD_cons,byteNonzero,↓reduceIte] at position
    subst pc
    change world=⟨output,none⟩ at sameWorld
    subst world
    have consumed := put_string_byte_world owned caller current base stop resources byte rest expected
      payload stderr output currentInput errorStream represented
    apply eventually_trans stringMachine _ _ _ consumed
    rintro ⟨⟨next,pc⟩,⟨nextOutput,status⟩⟩ result
    rcases result with normal | failed
    · obtain ⟨position,live,sameError,nextPayload,nextInput,nextRepresented⟩ := normal
      dsimp only at position live sameError nextInput nextRepresented
      subst pc
      subst status
      exact induction next nextPayload nextOutput nextInput
        (fun value member => nonzero value (by simp only [List.mem_cons]; exact Or.inr member))
        sameError nextRepresented
    · exact Eventually.done _ (Or.inr failed)

/-- A nonempty guard entry completes through one byte and the finite suffix loop. -/
theorem put_string_guard_loop_world (owned : BitVec 64 → Prop) (caller data : MachineData)
    (base stop : Int64) (resources : StringResources owned caller base stop)
    (byte : UInt8) (rest expected : List UInt8) (payload stderr : ByteArray) (output : OutputWorld)
    (input : StringLoopInput owned caller base (byte::rest) payload data)
    (nonzero : ∀ value, value ∈ (byte::rest) → value ≠ 0)
    (errorStream : output.stderr=stderr)
    (represented : output.stdout.toList++payload.toList++(byte::rest)=expected) :
    Eventually stringMachine (StringResult owned caller base stop stderr expected)
      ⟨⟨data,base+79⟩,⟨output,none⟩⟩ := by
  have consumed := put_string_byte_world owned caller data base stop resources byte rest expected payload stderr output
    input errorStream represented
  apply eventually_trans stringMachine _ _ _ consumed
  rintro ⟨⟨next,pc⟩,⟨nextOutput,status⟩⟩ result
  rcases result with normal | failed
  · obtain ⟨position,live,sameError,nextPayload,nextInput,nextRepresented⟩ := normal
    dsimp only at position live sameError nextInput nextRepresented
    subst pc
    subst status
    exact put_string_tail_loop_world owned caller base stop resources expected stderr rest next nextPayload nextOutput
      nextInput (fun value member => nonzero value (by simp only [List.mem_cons]; exact Or.inr member))
      sameError nextRepresented
  · exact Eventually.done _ (Or.inr failed)

end Mochi.Machine.Mread
#print axioms Mochi.Machine.Mread.put_string_tail_loop_world
#print axioms Mochi.Machine.Mread.put_string_guard_loop_world
