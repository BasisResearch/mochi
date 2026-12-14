import MochiMread.ScalarFallback

namespace Mochi.Machine.Mread.Syscall
open Mochi.Machine.Mmap Mochi.Machine.Mmap.Encoding
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

/-- Recognized scalar instructions retain their exact executable-access effects. -/
theorem scalar_fallback_cpu_scalar (fallback : MachineState → Effects)
    (data : MachineData) (pc : Int64) (decoded : Decoded)
    (fetched : fetchFillScalar data.dmem pc=some decoded) :
    optionalCpuEngine (scalarFallbackCpu fallback) ⟨data,pc⟩=stepWith fetchFillScalar ⟨data,pc⟩ := by
  have original : kernelCpu ⟨data,pc⟩=some (instruction decoded ⟨data,pc⟩) := by
    simp only [kernelCpu,fetched,stepReader]
  simp only [optionalCpuEngine,scalarFallbackCpu,original,stepWith,fetched]
  rcases decoded with ⟨size,kind⟩
  cases kind <;> rfl

/-- Recognized unsigned division retains its exact executable-access effects. -/
theorem scalar_fallback_cpu_divide (fallback : MachineState → Effects)
    (data : MachineData) (pc : Int64) (decoded : Divide64Decoded)
    (scalar : fetchFillScalar data.dmem pc=none)
    (division : divide64Fetch data.dmem pc=some decoded) :
    optionalCpuEngine (scalarFallbackCpu fallback) ⟨data,pc⟩=divide64Instruction decoded ⟨data,pc⟩ := by
  simp only [optionalCpuEngine,scalarFallbackCpu,kernelCpu,scalar,division,stepReader,divide64Instruction]

/-- Existing parameterized scalar and division blocks run unchanged in the extension. -/
theorem scalar_fallback_executor (fallback : MachineState → Effects) :
    ReaderScalarExecutor (optionalCpuEngine (scalarFallbackCpu fallback)) :=
  ⟨scalar_fallback_cpu_scalar fallback,scalar_fallback_cpu_divide fallback⟩

end Mochi.Machine.Mread.Syscall
#print axioms Mochi.Machine.Mread.Syscall.scalar_fallback_cpu_scalar
#print axioms Mochi.Machine.Mread.Syscall.scalar_fallback_cpu_divide
#print axioms Mochi.Machine.Mread.Syscall.scalar_fallback_executor
