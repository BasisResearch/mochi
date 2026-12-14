import MochiMmap.Executor
namespace Mochi.Machine.Mmap

theorem runsWith_stop (execute : MachineState → Effects) (stop : Int64)
    (post : MachineState → Prop) (fuel : Nat) (state : MachineState)
    (position : state.pc=stop) (completed : post state) :
    runsWith execute stop post fuel state := by
  rw [runsWith.eq_def]
  dsimp only
  rw [ite_eq_left position]
  exact completed

end Mochi.Machine.Mmap
#print axioms Mochi.Machine.Mmap.runsWith_stop
