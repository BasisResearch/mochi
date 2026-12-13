import MochiMmap.World
import MochiMmap.LinuxOpenAbi
import MochiMmap.EffectsConj

namespace Mochi.Machine.Mmap

/-- The supplied external actions admit a successor whenever they establish a postcondition. -/
theorem worldWithCpu_witness {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (hExternal : ∀ s post, external s post → ∃ t, post t)
    (s : WorldState World) (post : WorldState World → Prop)
    (h : worldWithCpu cpuStep external s post) : ∃ t, post t := by
  cases hCpu : cpuStep s.cpu with
  | none =>
    apply hExternal s post
    simpa only [worldWithCpu,hCpu] using h
  | some effects =>
    have hEffects : effects.All (fun cpu => post ⟨cpu,s.world⟩) := by
      simpa only [worldWithCpu,hCpu] using h
    obtain ⟨cpu,hPost⟩ := effects_all_witness effects _ hEffects
    exact ⟨⟨cpu,s.world⟩,hPost⟩

/-- Completion has an actual final-state witness under inhabited external actions. -/
theorem eventually_world_witness {World : Type} (cpuStep : MachineState → Option Effects)
    (external : WorldState World → (WorldState World → Prop) → Prop)
    (hExternal : ∀ s post, external s post → ∃ t, post t)
    (post : WorldState World → Prop) (initial : WorldState World)
    (h : Eventually (worldWithCpu cpuStep external) post initial) : ∃ t, post t := by
  induction h with
  | done s hs => exact ⟨s,hs⟩
  | step s middle hStep _ ih =>
    obtain ⟨t,hMiddle⟩ := worldWithCpu_witness cpuStep external hExternal s middle hStep
    exact ih t hMiddle

/-- The existing Linux open dispatcher supplies an inhabited external action. -/
theorem libcOpenExternal_witness (runtime : LinuxOpenReply → MachineState → Effects)
    (s : WorldState LinuxOpenStream) (post : WorldState LinuxOpenStream → Prop)
    (h : libcOpenExternal runtime s post) : ∃ t, post t := by
  obtain ⟨cpu,hPost⟩ := effects_all_witness (runtime s.world.current s.cpu) _ h
  exact ⟨⟨cpu,s.world.advance⟩,hPost⟩

end Mochi.Machine.Mmap
