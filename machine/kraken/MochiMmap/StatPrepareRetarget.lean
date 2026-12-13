import MochiMmap.FstatPrepared

namespace Mochi.Machine.Mmap

/-- The two argument moves retain their original data when both fetched sites agree. -/
theorem StatPrepareInputs.retarget
    (cpuBefore cpuAfter : MachineState → Option Effects) (large : Bool) (fsBase : BitVec 64)
    (d : MachineData) (pc : Int64) (inputs : StatPrepareInputs cpuBefore large fsBase d pc)
    (hWindow : ∀ e : MachineData, ∀ offset, offset < (if large then 7 else 5) →
      optionalCpuEngine cpuAfter ⟨e,pc+.ofNat offset⟩=optionalCpuEngine cpuBefore ⟨e,pc+.ofNat offset⟩) :
    StatPrepareInputs cpuAfter large fsBase d pc := by
  refine { bytes := inputs.bytes, code := ?_ }
  intro e offset member bytes
  have bound : offset < (if large then 7 else 5) := by
    cases large <;> simp_all <;> omega
  exact (hWindow e offset bound).trans (inputs.code e offset member bytes)

end Mochi.Machine.Mmap

