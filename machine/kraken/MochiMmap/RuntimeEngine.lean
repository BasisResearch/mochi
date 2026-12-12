module

public import MochiMmap.Executor

@[expose] public section
namespace Mochi.Machine.Mmap

/-- One supplied runtime entry around a caller-selected instruction engine. -/
def runtimeEngine (execute : MachineState → Effects) (entry : Int64)
    (runtime : MachineState → Effects) (s : MachineState) : Effects :=
  if s.pc = entry then runtime s else execute s

/-- The existing scalar runtime dispatcher is an exact instance. -/
theorem runtimeEngine_using (lookup : DataMem → Int64 → Option Encoding.Decoded)
    (entry : Int64) (runtime : MachineState → Effects) :
    runtimeEngine (stepWith lookup) entry runtime = withRuntimeUsing lookup entry runtime := rfl

theorem runtimeEngine_code (execute : MachineState → Effects) (entry : Int64)
    (runtime : MachineState → Effects) (s : MachineState) (hne : s.pc ≠ entry) :
    runtimeEngine execute entry runtime s = execute s := by
  simp only [runtimeEngine,hne,↓reduceIte]

theorem runtimeEngine_call (execute : MachineState → Effects) (entry : Int64)
    (runtime : MachineState → Effects) (s : MachineState) (heq : s.pc = entry) :
    runtimeEngine execute entry runtime s = runtime s := by
  simp only [runtimeEngine,heq,↓reduceIte]

end Mochi.Machine.Mmap
